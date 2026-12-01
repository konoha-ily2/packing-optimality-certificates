import PackLean.Formal.Spec

/-!
# Reflections do not change the claims

`Spec.lean` states each claim with rotations and translations only (`Fits`, `IsMinEdge`), and
also defines the variant with reflections allowed (`FitsRefl`, `IsMinEdgeRefl`).  This file proves,
without changing `Spec.lean`, that the two agree whenever the piece `K` is one of the five
Platonic solids:

* `fitsRefl_iff_fits` : `FitsRefl K C n s ↔ Fits K C n s`, for every container `C`, every `n`
  and every `s`;
* `isMinEdgeRefl_iff` : `IsMinEdgeRefl K C n s ↔ IsMinEdge K C n s`.

The reason: each solid is mapped onto itself by a reflection `r` (determinant `-1`) — the swap
of the first two coordinates for the tetrahedron, `x₀ ↦ -x₀` for the other four.  A placement
`g` with determinant `-1` can be replaced by `g ∘ r`, which places the same set
(`g '' (r '' K) = g '' K`) and has determinant `1`.
-/

namespace PackLean.Formal

open scoped Pointwise

noncomputable section

/-! ## 1. A piece with a reflection symmetry -/

/-- The linear part of a placement has determinant `1` or `-1`. -/
theorem det_motion (g : Motion) :
    LinearMap.det (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1 ∨
      LinearMap.det (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1 := by
  have h := LinearMap.normDet_eq_abs_det (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3)
  have h1 : (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3).normDet = 1 :=
    g.linearIsometryEquiv.toLinearIsometry.normDet_eq_one
  rw [h1] at h
  exact (abs_eq (by norm_num)).1 h.symm

/-- If a reflection `r` (determinant `-1`) maps `K` onto itself, every placement can be made proper
without changing the placed set. -/
theorem exists_proper_of_refl {K : Set E3} (r : E3 ≃ₗᵢ[ℝ] E3)
    (hr : LinearMap.det (r.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1) (hK : r '' K = K) (g : Motion) :
    ∃ g' : Motion, IsProper g' ∧ g' '' K = g '' K := by
  rcases det_motion g with h | h
  · exact ⟨g, h, rfl⟩
  · refine ⟨r.toAffineIsometryEquiv.trans g, ?_, ?_⟩
    · have hlin :
          ((r.toAffineIsometryEquiv.trans g).linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3)
          = (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ
            (r.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
        refine LinearMap.ext fun x => ?_
        rfl
      rw [IsProper, hlin, LinearMap.det_comp, h, hr]
      norm_num
    · rw [AffineIsometryEquiv.coe_trans, Set.image_comp]
      exact congrArg (g '' ·) hK

/-- With such a reflection, fitting with reflections allowed is the same as fitting without. -/
theorem fitsRefl_iff_fits_of_refl {K : Set E3} (r : E3 ≃ₗᵢ[ℝ] E3)
    (hr : LinearMap.det (r.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1) (hK : r '' K = K)
    (C : Set E3) (n : ℕ) (s : ℝ) : FitsRefl K C n s ↔ Fits K C n s := by
  refine ⟨fun hf => ?_, Fits.fitsRefl⟩
  obtain ⟨g, -, hin, hdis⟩ := hf
  choose g' hp himg using fun i => exists_proper_of_refl r hr hK (g i)
  refine ⟨g', fun i => hp i, fun i => (himg i).symm ▸ hin i, fun i j hij => ?_⟩
  rw [himg i, himg j]
  exact hdis i j hij

/-! ## 2. The reflections of the five solids -/

/-- The reflection in the plane orthogonal to `v`. -/
def reflV (v : E3) : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ v)ᗮ.reflection

theorem det_reflV {v : E3} (hv : v ≠ 0) :
    LinearMap.det ((reflV v).toLinearEquiv : E3 →ₗ[ℝ] E3) = -1 := by
  have h := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ v)ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h
  exact h

theorem reflV_apply (v x : E3) :
    reflV v x = x - (2 * (inner ℝ v x / ‖v‖ ^ 2)) • v := by
  rw [reflV, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id]
  module

/-- `x₀ ↦ -x₀`. -/
def e0 : E3 := EuclideanSpace.single 0 1
/-- The swap of the first two coordinates. -/
def e01 : E3 := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1

theorem reflV_e0_apply (x : E3) (i : Fin 3) :
    reflV e0 x i = if i = 0 then -x 0 else x i := by
  rw [reflV_apply]
  have hn : ‖e0‖ = 1 := by simp [e0]
  have hi : inner ℝ e0 x = x 0 := by simp [e0, EuclideanSpace.inner_single_left]
  rw [hn, hi]
  fin_cases i <;> simp [e0]
  ring

theorem reflV_e01_apply (x : E3) (i : Fin 3) :
    reflV e01 x i = if i = 0 then x 1 else if i = 1 then x 0 else x i := by
  rw [reflV_apply]
  have hn : ‖e01‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [e01, Fin.sum_univ_three]
    norm_num
  have hi : inner ℝ e01 x = x 0 - x 1 := by
    simp [e01, inner_sub_left, EuclideanSpace.inner_single_left]
  rw [hn, hi]
  fin_cases i <;> simp [e01] <;> ring

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := congrArg (fun x : E3 => x 0) h
  simp [e0] at this

theorem e01_ne_zero : e01 ≠ 0 := by
  intro h
  have := congrArg (fun x : E3 => x 0) h
  simp [e01] at this

/-- An involution that maps a set into itself maps it onto itself. -/
theorem image_eq_of_maps {r : E3 ≃ₗᵢ[ℝ] E3} (hrr : ∀ x, r (r x) = x) {V : Set E3}
    (h : ∀ x ∈ V, r x ∈ V) : r '' V = V := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 h) fun x hx => ⟨r x, h x hx, hrr x⟩

theorem reflV_reflV (v x : E3) : reflV v (reflV v x) = x :=
  Submodule.reflection_reflection _ x

/-- A linear isometry maps the convex hull of `V` onto the convex hull of its image. -/
theorem image_hull {r : E3 ≃ₗᵢ[ℝ] E3} {V : Set E3} (h : r '' V = V) :
    r '' convexHull ℝ V = convexHull ℝ V := by
  have := (r.toLinearEquiv.toLinearMap).image_convexHull V
  simpa [h] using this

/-- Membership in `{x | ∀ i, |x i| = c}` and the like only sees `|x 0|` and `x 0 = 0`. -/
theorem refl0_cube : reflV e0 '' cubeV = cubeV := by
  refine image_eq_of_maps (reflV_reflV e0) fun x hx i => ?_
  rw [reflV_e0_apply]
  split_ifs with h
  · subst h; rw [abs_neg]; exact hx 0
  · exact hx i

theorem refl0_oct : reflV e0 '' octV = octV := by
  refine image_eq_of_maps (reflV_reflV e0) fun x hx => ?_
  obtain ⟨k, hk, hj⟩ := hx
  refine ⟨k, ?_, fun j hjk => ?_⟩
  · rw [reflV_e0_apply]; split_ifs with h
    · subst h; rw [abs_neg]; exact hk
    · exact hk
  · rw [reflV_e0_apply]; split_ifs with h
    · subst h; rw [hj 0 hjk, neg_zero]
    · exact hj j hjk

theorem refl0_cyc {a b : ℝ} :
    ∀ x ∈ {x : E3 | ∃ k : Fin 3, x k = 0 ∧ |x (k + 1)| = a ∧ |x (k + 2)| = b},
      reflV e0 x ∈ {x : E3 | ∃ k : Fin 3, x k = 0 ∧ |x (k + 1)| = a ∧ |x (k + 2)| = b} := by
  intro x ⟨k, h0, h1, h2⟩
  refine ⟨k, ?_, ?_, ?_⟩ <;> rw [reflV_e0_apply] <;> split_ifs with h <;>
    simp_all [abs_neg]

theorem refl0_ico : reflV e0 '' icoV = icoV :=
  image_eq_of_maps (reflV_reflV e0) refl0_cyc

theorem refl0_dod : reflV e0 '' dodV = dodV := by
  refine image_eq_of_maps (reflV_reflV e0) fun x hx => ?_
  rcases hx with hx | hx
  · left
    intro i
    rw [reflV_e0_apply]
    split_ifs with h
    · subst h; rw [abs_neg]; exact hx 0
    · exact hx i
  · right
    exact refl0_cyc x hx

theorem refl01_tet : reflV e01 '' tetV = tetV := by
  refine image_eq_of_maps (reflV_reflV e01) fun x hx => ?_
  have hx' : ∀ y : E3, y = !₂[y 0, y 1, y 2] := fun y => by
    ext i; fin_cases i <;> rfl
  rw [hx' (reflV e01 x)]
  simp only [reflV_e01_apply]
  simp only [tetV, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-! ## 3. The five solids -/

theorem refl_tet : reflV e01 '' tet = tet := image_hull refl01_tet
theorem refl_cube : reflV e0 '' cube = cube := image_hull refl0_cube
theorem refl_oct : reflV e0 '' oct = oct := image_hull refl0_oct
theorem refl_ico : reflV e0 '' ico = ico := image_hull refl0_ico
theorem refl_dod : reflV e0 '' dod = dod := image_hull refl0_dod

/-- The five Platonic solids of `Spec.lean`. -/
def IsPlatonic (K : Set E3) : Prop := K = tet ∨ K = cube ∨ K = oct ∨ K = ico ∨ K = dod

/-- Each of the five solids is mapped onto itself by a reflection. -/
theorem exists_refl {K : Set E3} (hK : IsPlatonic K) :
    ∃ r : E3 ≃ₗᵢ[ℝ] E3,
      LinearMap.det (r.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1 ∧ r '' K = K := by
  rcases hK with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, det_reflV e01_ne_zero, refl_tet⟩
  · exact ⟨_, det_reflV e0_ne_zero, refl_cube⟩
  · exact ⟨_, det_reflV e0_ne_zero, refl_oct⟩
  · exact ⟨_, det_reflV e0_ne_zero, refl_ico⟩
  · exact ⟨_, det_reflV e0_ne_zero, refl_dod⟩

/-- **Reflections do not help** when the piece is a Platonic solid (any container, any `n`). -/
theorem fitsRefl_iff_fits {K : Set E3} (hK : IsPlatonic K) (C : Set E3) (n : ℕ) (s : ℝ) :
    FitsRefl K C n s ↔ Fits K C n s := by
  obtain ⟨r, hr, hrK⟩ := exists_refl hK
  exact fitsRefl_iff_fits_of_refl r hr hrK C n s

/-- **The minimal edge is the same with reflections allowed** (piece a Platonic solid). -/
theorem isMinEdgeRefl_iff {K : Set E3} (hK : IsPlatonic K) (C : Set E3) (n : ℕ) (s : ℝ) :
    IsMinEdgeRefl K C n s ↔ IsMinEdge K C n s := by
  have h : {s | 0 ≤ s ∧ FitsRefl K C n s} = {s | 0 ≤ s ∧ Fits K C n s} := by
    ext t; simp only [Set.mem_ofPred_eq, fitsRefl_iff_fits hK]
  rw [IsMinEdgeRefl, IsMinEdge, h]

/-- The same for the enclosure claims: with reflections allowed, the copies still fit at no edge
below `a` (fitting at `b` with rotations only is the stronger half and is unchanged). -/
theorem edgeBetween_refl {K : Set E3} (hK : IsPlatonic K) {C : Set E3} {n : ℕ} {a b : ℝ}
    (h : EdgeBetween K C n a b) : ∀ s, 0 ≤ s → FitsRefl K C n s → a ≤ s :=
  fun s hs hf => h.1 s hs ((fitsRefl_iff_fits hK C n s).1 hf)

end

end PackLean.Formal
