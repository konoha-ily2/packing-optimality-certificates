import p4_simplex_center_theorem_1217_astra
import p4_packing_inballs_1217_astra

namespace P4SimplexBalls
open scoped InnerProductSpace
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem packing_at_threshold {d : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → Vec d)
    (hv : P4SimplexWalls.Gram d v) (r : ℝ) (hr : 0 < r) :
    ∃ g : Fin (d+2) → Vec d ≃ᵃⁱ[ℝ] Vec d,
      (∀ i, g i '' Metric.closedBall (0 : Vec d) r ⊆
        {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ r+2*r/(d:ℝ)}) ∧
      ∀ i j, i ≠ j → Disjoint
        (interior (g i '' Metric.closedBall (0 : Vec d) r))
        (interior (g j '' Metric.closedBall (0 : Vec d) r)) := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let c : Fin (d+2) → Vec d := Fin.cases 0 (fun i => (2*r) • v i)
  have hvn (j : Fin (d+1)) : ‖v j‖ = 1 := by
    have h := hv.1 j
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v j)]
  have hw (i : Fin (d+2)) (j : Fin (d+1)) : ⟪-v j,c i⟫_ℝ ≤ 2*r/(d:ℝ) := by
    induction i using Fin.cases with
    | zero => simpa [c] using (show 0 ≤ 2*r/(d:ℝ) by positivity)
    | succ i =>
      simp only [c, Fin.cases_succ, real_inner_smul_right, inner_neg_left]
      by_cases h : j = i
      · subst j
        rw [hv.1]
        linarith [show 0 ≤ 2*r/(d:ℝ) by positivity]
      · rw [hv.2 _ _ h]
        ring_nf
        exact le_rfl
  have hsep (i j : Fin (d+2)) (hij : i ≠ j) : 2*r ≤ dist (c i) (c j) := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => simp [c, norm_smul, hvn, abs_of_pos hr]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [c, norm_smul, hvn, abs_of_pos hr]
      | succ j =>
        have hh : i ≠ j := fun h => hij (congrArg Fin.succ h)
        have hnorm : 1 ≤ ‖v i-v j‖ := by
          apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
          rw [norm_sub_sq_real,hvn i,hvn j,hv.2 i j hh,neg_div]
          linarith [show 0 ≤ 1/(d:ℝ) by positivity]
        simp only [c, Fin.cases_succ, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ 2*r)]
        exact le_mul_of_one_le_right (by positivity) hnorm
  let g := fun i => AffineIsometryEquiv.constVAdd ℝ (Vec d) (c i)
  have hg (i : Fin (d+2)) : g i 0 = c i := by simp [g, AffineIsometryEquiv.coe_constVAdd]
  have himage (i : Fin (d+2)) :
      g i '' Metric.closedBall (0 : Vec d) r = Metric.closedBall (c i) r := by
    simpa only [AffineIsometryEquiv.coe_toIsometryEquiv, hg i] using
      (g i).toIsometryEquiv.image_closedBall 0 r
  refine ⟨g, ?_, ?_⟩
  · intro i x hx j
    rw [himage, Metric.mem_closedBall, dist_eq_norm] at hx
    have hinner := real_inner_le_norm (-v j) (x-c i)
    rw [norm_neg, hvn, one_mul, inner_sub_right] at hinner
    linarith [hw i j]
  · intro i j hij
    rw [himage, himage, interior_closedBall (c i) (hr := ne_of_gt hr),
      interior_closedBall (c j) (hr := ne_of_gt hr)]
    exact (P4PackingInballs.balls_disjoint_iff _ _ _).mpr (hsep i j hij)

#print axioms P4SimplexBalls.packing_at_threshold
end P4SimplexBalls

