import PackLean.Formal.Spec

/-! The inball reduction for LB1/P4, from actual interior-disjoint
affine-isometric placements to separated centers and eroded wall bounds.
The abstract statements do not need dimension, convexity or compactness.
Only the final specialization uses the existing three-dimensional
packing predicate. Reflections may be allowed or forbidden. -/

namespace P4PackingInballs
open scoped InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translating and orienting a body carries the entire explicit closed
inball to the same-radius closed ball about its moved center. -/
theorem placed_closedBall_subset {K : Set E} {a : E} {r : ℝ}
    (hK : Metric.closedBall a r ⊆ K) (g : E ≃ᵃⁱ[ℝ] E) :
    Metric.closedBall (g a) r ⊆ g '' K := by
  have he : g '' Metric.closedBall a r = Metric.closedBall (g a) r := by
    simpa only [AffineIsometryEquiv.coe_toIsometryEquiv] using g.toIsometryEquiv.image_closedBall a r
  rw [← he]
  exact Set.image_mono hK

/-- The open inball lies in the interior of the placed piece, even at
touching configurations and without smoothness or convexity. -/
theorem placed_ball_subset_interior {K : Set E} {a : E} {r : ℝ}
    (hK : Metric.closedBall a r ⊆ K) (g : E ≃ᵃⁱ[ℝ] E) :
    Metric.ball (g a) r ⊆ interior (g '' K) :=
  interior_maximal (Metric.ball_subset_closedBall.trans (placed_closedBall_subset hK g))
    Metric.isOpen_ball

/-- The exact midpoint criterion for congruent inballs; the equality
case allows boundary contact. -/
theorem balls_disjoint_iff (p q : E) (r : ℝ) :
    Disjoint (Metric.ball p r) (Metric.ball q r) ↔ 2*r ≤ dist p q := by
  constructor
  · intro hd
    by_contra! hlt
    let m := midpoint ℝ p q
    have hp : m ∈ Metric.ball p r := by
      rw [Metric.mem_ball]
      have hh : dist m p = (2 : ℝ)⁻¹ * dist p q := by
        dsimp only [m]
        rw [dist_midpoint_left,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      rw [hh]
      linarith only [hlt]
    have hq : m ∈ Metric.ball q r := by
      rw [Metric.mem_ball]
      have hh : dist m q = (2 : ℝ)⁻¹ * dist p q := by
        dsimp only [m]
        rw [dist_midpoint_right,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      rw [hh]
      linarith only [hlt]
    exact Set.disjoint_left.mp hd hp hq
  · intro hdist
    apply Set.disjoint_left.mpr
    intro z hp hq
    rw [Metric.mem_ball] at hp hq
    have ht := dist_triangle p z q
    rw [dist_comm p z] at ht
    linarith

/-- The extreme point of the inball in a unit wall direction gives the
inward shift of that wall, with both boundary inequalities non-strict. -/
theorem wall_of_placed_ball {K C : Set E} {a w : E} {b r : ℝ}
    (g : E ≃ᵃⁱ[ℝ] E) (hK : Metric.closedBall a r ⊆ K) (hr : 0 ≤ r)
    (hfit : g '' K ⊆ C) (hwall : ∀ x ∈ C, ⟪w,x⟫_ℝ ≤ b) (hw : ‖w‖ = 1) :
    ⟪w,g a⟫_ℝ ≤ b-r := by
  have hx : g a + r • w ∈ Metric.closedBall (g a) r := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hw,mul_one]
  have h := hwall _ (hfit (placed_closedBall_subset hK g hx))
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hw] at h
  linarith

/-- Necessary conditions on inball centers for any family of legal
placements. Arbitrary wall indexing includes every finite wall system. -/
theorem packing_inball_centers {I J : Type*} {K C : Set E} {a : E} {r : ℝ}
    (hK : Metric.closedBall a r ⊆ K) (hr : 0 ≤ r) (g : I → E ≃ᵃⁱ[ℝ] E)
    (hfit : ∀ i, g i '' K ⊆ C)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K)))
    (w : J → E) (b : J → ℝ) (hw : ∀ j, ‖w j‖ = 1)
    (hwall : ∀ x ∈ C, ∀ j, ⟪w j,x⟫_ℝ ≤ b j) :
    (∀ i j, i ≠ j → 2*r ≤ dist (g i a) (g j a)) ∧
      (∀ i j, ⟪w j,g i a⟫_ℝ ≤ b j-r) := by
  constructor
  · intro i j hij
    apply (balls_disjoint_iff _ _ _).1
    exact (hdis i j hij).mono (placed_ball_subset_interior hK (g i))
      (placed_ball_subset_interior hK (g j))
  · intro i j
    exact wall_of_placed_ball (g i) hK hr (hfit i) (fun x hx => hwall x hx j) (hw j)

/-- Direct corollary for the repository's FitsWith (proper placements
or reflections, depending on G), with a homothetically scaled container.
The wall premise is required only in the unscaled container. -/
theorem fitsWith_inball_centers {J : Type*} {G : Set PackLean.Formal.Motion}
    {K C : Set PackLean.Formal.E3} {a : PackLean.Formal.E3} {r s : ℝ} {N : ℕ}
    (hK : Metric.closedBall a r ⊆ K) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hf : PackLean.Formal.FitsWith G K C N s)
    (w : J → PackLean.Formal.E3) (b : J → ℝ) (hw : ∀ j, ‖w j‖ = 1)
    (hwall : ∀ x ∈ C, ∀ j, ⟪w j,x⟫_ℝ ≤ b j) :
    ∃ c : Fin N → PackLean.Formal.E3,
      (∀ i j, i ≠ j → 2*r ≤ dist (c i) (c j)) ∧
      (∀ i j, ⟪w j,c i⟫_ℝ ≤ s*b j-r) := by
  obtain ⟨g,_,hfit,hdis⟩ := hf
  refine ⟨fun i => g i a,packing_inball_centers hK hr g hfit hdis w (fun j => s*b j) hw ?_⟩
  rintro _ ⟨x,hx,rfl⟩ j
  rw [real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (hwall x hx j) hs

#print axioms placed_closedBall_subset
#print axioms placed_ball_subset_interior
#print axioms balls_disjoint_iff
#print axioms wall_of_placed_ball
#print axioms packing_inball_centers
#print axioms fitsWith_inball_centers

end P4PackingInballs
