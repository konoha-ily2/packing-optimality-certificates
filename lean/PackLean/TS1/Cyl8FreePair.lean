import PackLean.TS1.Cyl8FreeRigidity

/-! Applying the single-cylinder equality theorem to disjoint pieces.
This first proves that each axis is a coordinate axis; coincidence is separate. -/
namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise
noncomputable section

theorem cyl8_inverse_point_measure (g : Motion) (p : E3) :
    let a := fun i => rotMat g i 2
    let c := fun i => g 0 i-p i
    let y := g.symm p
    cyl8Axial a c = -y 2 ∧ cyl8Radial a c ^ 2 = y 0^2+y 1^2 := by
  let R := rotMat g
  let a := fun i => R i 2
  let c := fun i => g 0 i-p i
  let y := g.symm p
  change cyl8Axial a c = -y 2 ∧ cyl8Radial a c ^ 2 = y 0^2+y 1^2
  have hC (i : Fin 3) : c i = -(R i 0*y 0+R i 1*y 1+R i 2*y 2) := by
    have hg : g y = p := by simp [y]
    have he := congrArg (fun p : E3 => p i) hg
    change g y i = p i at he
    rw [motion_apply_coord,Fin.sum_univ_three] at he
    change R i 0*y 0+R i 1*y 1+R i 2*y 2+g 0 i=p i at he
    dsimp only [c]
    linarith
  have horth : ∀ k j, ∑ i, R i k * R i j = if k = j then 1 else 0 := fun k j => by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
      (rotMat_mem_orthogonal g)) k) j
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using h
  have o00 := horth 0 0
  have o11 := horth 1 1
  have o01 := horth 0 1
  have o20 := horth 2 0
  have o21 := horth 2 1
  have o22 := horth 2 2
  simp only [Fin.sum_univ_three, ite_true, ite_false, Fin.reduceEq] at o00 o11 o01 o20 o21 o22
  have hu : cyl8Axial a c = -y 2 := by
    dsimp only [cyl8Axial,a]
    rw [hC 0,hC 1,hC 2]
    linear_combination -(y 0)*o20-(y 1)*o21-(y 2)*o22
  refine ⟨hu,?_⟩
  unfold cyl8Radial
  rw [Real.sq_sqrt (by positivity),hu]
  have hd (i : Fin 3) : c i-(-y 2)*a i = -(R i 0*y 0+R i 1*y 1) := by
    rw [hC i]; dsimp only [a]; ring
  rw [hd 0,hd 1,hd 2]
  linear_combination (y 0)^2*o00+(y 1)^2*o11+2*y 0*y 1*o01

theorem cyl8_inverse_origin_measure (g : Motion) :
    let a := fun i => rotMat g i 2
    let c := fun i => g 0 i
    let y := g.symm 0
    cyl8Axial a c = -y 2 ∧ cyl8Radial a c ^ 2 = y 0^2+y 1^2 := by
  simpa only [PiLp.zero_apply,sub_zero] using cyl8_inverse_point_measure g 0

theorem cyl8_point_mem_interior {K : Set E3} {ρ L : ℝ}
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (p : E3)
    (ha : |cyl8Axial (fun i => rotMat g i 2) (fun i => g 0 i-p i)| < L/2)
    (hr : cyl8Radial (fun i => rotMat g i 2) (fun i => g 0 i-p i)^2 < ρ^2) :
    p ∈ interior (g '' K) := by
  obtain ⟨e₁,e₂⟩ := cyl8_inverse_point_measure g p
  dsimp only at e₁ e₂
  rw [e₁,abs_neg] at ha
  rw [e₂] at hr
  have hp := mem_interior_of_cyl hcyl hr ha
  refine mem_interior.2 ⟨g '' interior K,Set.image_mono interior_subset,
    g.toHomeomorph.isOpenMap _ isOpen_interior,?_⟩
  exact ⟨g.symm p,hp,by simp⟩

theorem cyl8_origin_or_interior {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ < L)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (hin : g '' K ⊆ (2*((1+1/√2)*ρ)) • cube) :
    (0:E3) ∈ g '' K ∧ ((0:E3) ∈ interior (g '' K) ∨
      cyl8IsAxis (fun i => rotMat g i 2)) := by
  let a := fun i => rotMat g i 2
  let c := fun i => g 0 i
  let y := g.symm 0
  obtain ⟨hax,hrad,hendpoint⟩ := cyl8_motion_endpoint_rigid hρ hL hcyl g hin
  obtain ⟨u,r⟩ := cyl8_inverse_origin_measure g
  change |cyl8Axial a c| < L/2 at hax
  change cyl8Axial a c = -y 2 at u
  rw [u,abs_neg] at hax
  have hr0 : 0 ≤ cyl8Radial a c := by unfold cyl8Radial; positivity
  change cyl8Radial a c ^ 2 = y 0^2+y 1^2 at r
  change cyl8Radial a c ≤ ρ at hrad
  have hxy : y 0^2+y 1^2 ≤ ρ^2 := by
    rw [← r]
    exact pow_le_pow_left₀ hr0 hrad 2
  refine ⟨⟨y,hcyl y hxy hax.le,by simp [y]⟩,?_⟩
  rcases lt_or_eq_of_le hrad with h | h
  · left
    apply zero_mem_interior_image g
    apply mem_interior_of_cyl hcyl _ hax
    rw [← r]
    exact pow_lt_pow_left₀ h hr0 (by decide)
  · exact Or.inr (hendpoint h)

theorem cyl8_origin_closure_interior {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hconv : Convex ℝ K)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (h0 : (0:E3) ∈ g '' K) :
    (0:E3) ∈ closure (interior (g '' K)) := by
  have hz : (0:E3) ∈ interior K := by
    apply mem_interior_of_cyl hcyl
    · simp
      positivity
    · simp
      positivity
  have hnon : (interior (g '' K)).Nonempty := by
    refine ⟨g 0,mem_interior.2 ⟨g '' interior K,Set.image_mono interior_subset,
      g.toHomeomorph.isOpenMap _ isOpen_interior,?_⟩⟩
    exact ⟨0,hz,rfl⟩
  have hc : Convex ℝ (g '' K) := hconv.affine_image g.toAffineEquiv.toAffineMap
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hnon]
  exact subset_closure h0

theorem cyl8_two_axes {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ < L) (hconv : Convex ℝ K)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g h : Motion) (hg : g '' K ⊆ (2*((1+1/√2)*ρ)) • cube)
    (hh : h '' K ⊆ (2*((1+1/√2)*ρ)) • cube)
    (hdis : Disjoint (interior (g '' K)) (interior (h '' K))) :
    cyl8IsAxis (fun i => rotMat g i 2) ∧ cyl8IsAxis (fun i => rotMat h i 2) := by
  have hl : 0 < L := (by positivity : 0 < (1+1/√2)*ρ).trans hL
  obtain ⟨h₀,ha⟩ := cyl8_origin_or_interior hρ hL hcyl g hg
  obtain ⟨h₁,hb⟩ := cyl8_origin_or_interior hρ hL hcyl h hh
  have hc₀ := cyl8_origin_closure_interior hρ hl hconv hcyl g h₀
  have hc₁ := cyl8_origin_closure_interior hρ hl hconv hcyl h h₁
  constructor
  · rcases ha with ha | ha
    · obtain ⟨p,hp,hq⟩ := mem_closure_iff.mp hc₁ _ isOpen_interior ha
      exact ((Set.disjoint_left.mp hdis) hp hq).elim
    · exact ha
  · rcases hb with hb | hb
    · obtain ⟨p,hp,hq⟩ := mem_closure_iff.mp hc₀ _ isOpen_interior hb
      exact ((Set.disjoint_left.mp hdis) hq hp).elim
    · exact hb

#print axioms cyl8_two_axes
end
end PackLean.TS1
