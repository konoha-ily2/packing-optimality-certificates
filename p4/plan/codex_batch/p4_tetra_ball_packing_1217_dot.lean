import p4_tetra_bound_1217
import p4_regular_simplex_exists_1217_astra

namespace TetraSix
open scoped InnerProductSpace
open P4SimplexWalls

def BallPacking (v : Fin 4 → Space) (n : ℕ) (a r : ℝ) : Prop :=
  ∃ g : Fin n → Space ≃ᵃⁱ[ℝ] Space,
    (∀ i, g i '' Metric.closedBall (0 : Space) r ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ a}) ∧
    ∀ i j, i ≠ j → Disjoint
      (interior (g i '' Metric.closedBall (0 : Space) r))
      (interior (g j '' Metric.closedBall (0 : Space) r))

theorem ballPacking_iff_centres (v : Fin 4 → Space) (hv : Gram 3 v)
    (n : ℕ) (a r : ℝ) (hr : 0 < r) :
    BallPacking v n a r ↔
    ∃ c : Fin n → Space,
      (∀ i j, ⟪-v j,c i⟫_ℝ ≤ a-r) ∧
      ∀ i j, i ≠ j → 2*r ≤ dist (c i) (c j) := by
  have hunit (j : Fin 4) : ‖-v j‖ = 1 := by
    rw [norm_neg]
    have h := hv.1 j
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v j)]
  constructor
  · rintro ⟨g, hfit, hdis⟩
    obtain ⟨hs, hw⟩ := P4PackingInballs.packing_inball_centers
      (K := Metric.closedBall (0 : Space) r) Set.Subset.rfl hr.le g hfit hdis
      (fun j => -v j) (fun _ => a) hunit (fun _ hx => hx)
    exact ⟨fun i => g i 0, hw, hs⟩
  · rintro ⟨c, hw, hs⟩
    let g := fun i => AffineIsometryEquiv.constVAdd ℝ Space (c i)
    have hg (i : Fin n) : g i 0 = c i := by
      simp [g, AffineIsometryEquiv.coe_constVAdd]
    have himage (i : Fin n) :
        g i '' Metric.closedBall (0 : Space) r = Metric.closedBall (c i) r := by
      simpa only [AffineIsometryEquiv.coe_toIsometryEquiv, hg i] using
        (g i).toIsometryEquiv.image_closedBall 0 r
    refine ⟨g, ?_, ?_⟩
    · intro i x hx j
      rw [himage, Metric.mem_closedBall, dist_eq_norm] at hx
      have hinner := real_inner_le_norm (-v j) (x-c i)
      rw [hunit, one_mul, inner_sub_right] at hinner
      linarith [hw i j]
    · intro i j hij
      rw [himage, himage, interior_closedBall (c i) (hr := ne_of_gt hr), interior_closedBall (c j) (hr := ne_of_gt hr)]
      exact (P4PackingInballs.balls_disjoint_iff _ _ _).mpr (hs i j hij)

theorem six_ballPacking_iff (v : Fin 4 → Space) (hv : Gram 3 v)
    (a r : ℝ) (hr : 0 < r) :
    BallPacking v 6 a r ↔ 1 + 7 / Real.sqrt 78 ≤ a/r := by
  constructor
  · rintro ⟨g,hfit,hdis⟩
    exact packing (by decide) hr v hv _ 0 g Set.Subset.rfl hfit hdis
  · intro h
    rw [ballPacking_iff_centres v hv 6 a r hr]
    have hw : r * (7 / Real.sqrt 78) ≤ a-r := by
      have h' := (le_div_iff₀ hr).mp h
      nlinarith only [h']
    obtain ⟨p, hwall, hsep⟩ := six_centres v hv
    refine ⟨fun i => r • p i, ?_, ?_⟩
    · intro i j
      rw [real_inner_smul_right]
      exact (mul_le_mul_of_nonneg_left (hwall i j) hr.le).trans hw
    · intro i j hij
      simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_comm r 2 ▸ mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using hsep i j hij) hr.le

#print axioms TetraSix.ballPacking_iff_centres
#print axioms TetraSix.six_ballPacking_iff

/-- The tetrahedral six-piece bound does not require congruent bodies. -/
theorem mixed_inballs_bound {n : ℕ} (hn : 6 ≤ n) {a r : ℝ} (hr : 0 < r)
    (v : Fin 4 → Space) (hv : Gram 3 v)
    (K : Fin n → Set Space) (z : Fin n → Space)
    (g : Fin n → Space ≃ᵃⁱ[ℝ] Space)
    (hin : ∀ i, Metric.closedBall (z i) r ⊆ K i)
    (hfit : ∀ i, g i '' K i ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ a})
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (g i '' K i)) (interior (g j '' K j))) :
    1 + 7 / Real.sqrt 78 ≤ a/r := by
  have hvn (j : Fin 4) : ‖-v j‖ = 1 := by
    rw [norm_neg]
    have hh := hv.1 j
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (v j)]
  have hball : BallPacking v n a r := (ballPacking_iff_centres v hv n a r hr).mpr
    ⟨fun i => g i (z i), (fun i j =>
      P4PackingInballs.wall_of_placed_ball (g i) (hin i) hr.le (hfit i)
        (fun _ hx => hx j) (hvn j)), fun i j hij =>
      (P4PackingInballs.balls_disjoint_iff _ _ _).mp
        ((hdis i j hij).mono
          (P4PackingInballs.placed_ball_subset_interior (hin i) (g i))
          (P4PackingInballs.placed_ball_subset_interior (hin j) (g j)))⟩
  obtain ⟨g',hf',hd'⟩ := hball
  exact packing hn hr v hv _ 0 g' Set.Subset.rfl hf' hd'

#print axioms TetraSix.mixed_inballs_bound

end TetraSix




