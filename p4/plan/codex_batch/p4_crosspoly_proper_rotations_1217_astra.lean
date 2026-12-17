import p4_hadamard_reverse_1217_astra
import p4_simplex_hadamard_forward_1217_dot

/-! Proper orientations suffice for the normalized crosspolytope. A
one-coordinate sign flip preserves the closed body and has real determinant
-1. This is combined with the previously checked Hadamard witness. -/

namespace P4CrosspolyProper

open scoped BigOperators InnerProductSpace Pointwise
open P4CrosspolyBody (Vec body l1)
open P4TransportPacking (Packed walls)

noncomputable def flip {d : ℕ} (j : Fin d) : Vec d ≃ₗᵢ[ℝ] Vec d :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin d =>
    if i = j then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
      else LinearIsometryEquiv.refl ℝ ℝ)

theorem flip_coord {d : ℕ} (j i : Fin d) (x : Vec d) :
    (flip j x).ofLp i = if i = j then -x.ofLp i else x.ofLp i := by
  unfold flip
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  change (if i = j then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ) (x.ofLp i) = _
  split_ifs <;> rfl

theorem flip_l1 {d : ℕ} (j : Fin d) (x : Vec d) : l1 (flip j x) = l1 x := by
  unfold l1
  apply Finset.sum_congr rfl
  intro i _
  rw [flip_coord]
  split_ifs <;> simp only [abs_neg]

theorem flip_mem_body {d : ℕ} (j : Fin d) (x : Vec d) : flip j x ∈ body d ↔ x ∈ body d := by
  change l1 (flip j x) ≤ Real.sqrt (d:ℝ) ↔ l1 x ≤ Real.sqrt (d:ℝ)
  rw [flip_l1]

theorem flip_body_image {d : ℕ} (j : Fin d) : flip j '' body d = body d := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (flip_mem_body j y).mpr hy
  · intro hx
    obtain ⟨y,rfl⟩ := (flip j).surjective x
    exact ⟨y,(flip_mem_body j y).mp hx,rfl⟩

noncomputable def detIso {d : ℕ} (U : Vec d ≃ₗᵢ[ℝ] Vec d) : ℝ :=
  LinearMap.det U.toLinearEquiv.toLinearMap

theorem det_flip {d : ℕ} (j : Fin d) : detIso (flip j) = -1 := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  unfold detIso
  rw [← LinearMap.det_toMatrix B.toBasis]
  have hm :
      LinearMap.toMatrix B.toBasis B.toBasis (flip j).toLinearEquiv.toLinearMap =
        Matrix.diagonal (fun i : Fin d => if i = j then (-1 : ℝ) else 1) := by
    ext i k
    rw [LinearMap.toMatrix_apply]
    change B.repr (flip j (B k)) i = _
    simp only [B, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, flip_coord]
    by_cases h : i = k
    · subst k
      simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, h]
  rw [hm, Matrix.det_diagonal, Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem det_iso_cases {d : ℕ} (U : Vec d ≃ₗᵢ[ℝ] Vec d) : detIso U = 1 ∨ detIso U = -1 := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  have h := B.det_to_matrix_orthonormalBasis_real (B.map U)
  have he : B.toBasis.det (B.map U) = detIso U := by
    change B.toBasis.det ((U.toLinearEquiv.toLinearMap : Vec d →ₗ[ℝ] Vec d) ∘ B.toBasis) =
      LinearMap.det U.toLinearEquiv.toLinearMap
    simp only [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rwa [he] at h

theorem det_iso_trans {d : ℕ} (F U : Vec d ≃ₗᵢ[ℝ] Vec d) :
    detIso (F.trans U) = detIso U * detIso F := by
  exact LinearMap.det_comp U.toLinearEquiv.toLinearMap F.toLinearEquiv.toLinearMap

theorem exists_proper_iso_same_body {d : ℕ} (j : Fin d) (U : Vec d ≃ₗᵢ[ℝ] Vec d) :
    ∃ V : Vec d ≃ₗᵢ[ℝ] Vec d, detIso V = 1 ∧ V '' body d = U '' body d := by
  rcases det_iso_cases U with he | he
  · exact ⟨U,he,rfl⟩
  · refine ⟨(flip j).trans U, ?_, ?_⟩
    · rw [det_iso_trans,he,det_flip]
      norm_num
    · change (U ∘ flip j) '' body d = U '' body d
      exact (Set.image_image U (flip j) (body d)).symm.trans
        (congrArg (fun K : Set (Vec d) => U '' K) (flip_body_image j))

/-- Precompose an affine placement with a body symmetry if its linear part
has negative determinant. This changes neither its image nor its centre. -/
theorem exists_proper_affine_same_body {d : ℕ} (j : Fin d) (g : Vec d ≃ᵃⁱ[ℝ] Vec d) :
    ∃ h : Vec d ≃ᵃⁱ[ℝ] Vec d,
      detIso h.linearIsometryEquiv = 1 ∧ h '' body d = g '' body d ∧ h 0 = g 0 := by
  rcases det_iso_cases g.linearIsometryEquiv with he | he
  · exact ⟨g,he,rfl,rfl⟩
  · let h : Vec d ≃ᵃⁱ[ℝ] Vec d := (flip j).toAffineIsometryEquiv.trans g
    refine ⟨h, ?_, ?_, ?_⟩
    · have hlinear : h.linearIsometryEquiv = (flip j).trans g.linearIsometryEquiv := by
        ext x
        rfl
      rw [hlinear,det_iso_trans,he,det_flip]
      norm_num
    · change (g ∘ flip j) '' body d = g '' body d
      exact (Set.image_image g (flip j) (body d)).symm.trans
        (congrArg (fun K : Set (Vec d) => g '' K) (flip_body_image j))
    · change g (flip j 0) = g 0
      rw [map_zero]

theorem hadamard_proper_pack_in_specified_simplex {d : ℕ} (hd : 0 < d)
    (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v)
    {M : P4HadamardCore.Square d} (hM : M.IsHadamard) :
    ∃ g : Fin (d+2) → Vec d ≃ᵃⁱ[ℝ] Vec d,
      (∀ i, detIso (g i).linearIsometryEquiv = 1) ∧
      Packed (((d:ℝ)+2) • convexHull ℝ (Set.range v)) (fun i => g i '' body d) := by
  obtain ⟨g,hg⟩ := P4HadamardReverse.hadamard_pack_in_specified_simplex hd v hv hM
  have hh (i : Fin (d+2)) := exists_proper_affine_same_body ⟨0,hd⟩ (g i)
  choose f hf himg hc using hh
  have he : (fun i => f i '' body d) = (fun i => g i '' body d) := funext himg
  exact ⟨f,hf,he ▸ hg⟩

theorem hadamard_proper_pack_at_threshold {d : ℕ} (hd : 0 < d)
    (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v)
    {M : P4HadamardCore.Square d} (hM : M.IsHadamard) :
    ∃ g : Fin (d+2) → Vec d ≃ᵃⁱ[ℝ] Vec d,
      (∀ i, detIso (g i).linearIsometryEquiv = 1) ∧
      Packed (walls (fun j => -v j) (fun _ => 1+2/(d:ℝ))) (fun i => g i '' body d) := by
  rw [P4HadamardReverse.threshold_walls_eq_scaled_simplex hd hv]
  exact hadamard_proper_pack_in_specified_simplex hd v hv hM

#print axioms flip_coord
#print axioms flip_l1
#print axioms flip_body_image
#print axioms det_flip
#print axioms det_iso_cases
#print axioms exists_proper_iso_same_body
#print axioms exists_proper_affine_same_body
#print axioms hadamard_proper_pack_in_specified_simplex
#print axioms hadamard_proper_pack_at_threshold


/-- Exact critical-size criterion, with every placement required to have
a determinant-+1 linear part. Translation is unrestricted. -/
theorem simplex_crosspoly_proper_threshold_iff_hadamard {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d+1) → Vec d) (hv : P4SimplexWalls.Gram d v) :
    (∃ g : Fin (d+2) → Vec d ≃ᵃⁱ[ℝ] Vec d,
      (∀ i, detIso (g i).linearIsometryEquiv = 1) ∧
      (∀ i, g i '' body d ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ 1+2/(d:ℝ)}) ∧
      (∀ i j, i ≠ j → Disjoint (interior (g i '' body d))
        (interior (g j '' body d)))) ↔
    (∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, M.IsHadamard) := by
  constructor
  · rintro ⟨g,_hproper,hfit,hdis⟩
    exact ((P4CriticalSigns.simplex_crosspoly_lower_and_critical_hadamard hd (by omega) v hv g
      hfit hdis).2 rfl).2
  · rintro ⟨M,hM⟩
    obtain ⟨g,hproper,hpacked⟩ := hadamard_proper_pack_at_threshold (by omega) v hv hM
    exact ⟨g,hproper,hpacked.1, fun _ _ hij => hpacked.2 hij⟩

#print axioms simplex_crosspoly_proper_threshold_iff_hadamard


end P4CrosspolyProper
