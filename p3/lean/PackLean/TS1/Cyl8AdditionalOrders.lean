import PackLean.TS1.Cyl8FourthCapacity
import PackLean.NS5L.HullEq

/-! The sufficient large-height interval for arbitrary regular prism orders.
    The two-copy construction uses the circumradius, whereas lower bounds
    and capacity use the inradius. -/

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L Set
open scoped Pointwise

noncomputable section

private theorem extra_circR_pos {m : ℕ} (hm : 3 ≤ m) : 0 < circR m := by
  unfold circR
  exact one_div_pos.mpr (mul_pos (by norm_num) (sin_pi_div_pos hm))

private def extra_prism_proj : E3 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := WithLp.toLp 2 ![y 0, y 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply]
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]

private theorem extra_prism_proj_sq (y : E3) :
    ‖extra_prism_proj y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- A regular prism is contained in its co-axial circumscribed cylinder. -/
theorem cyl8_prism_subset_circumscribed_cylinder {m : ℕ} (hm : 3 ≤ m) {L : ℝ} :
    prism m L ⊆ cyl8Cylinder (circR m) L := by
  intro p hp
  have hR := extra_circR_pos hm
  have hVert : prismV m L ⊆ extra_prism_proj ⁻¹' Metric.closedBall 0 (circR m) := by
    intro y hy
    obtain ⟨j, hy0, hy1, _⟩ := hy
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) hR.le).1
    rw [extra_prism_proj_sq, hy0, hy1]
    have hh := congrArg (fun a : ℝ => circR m ^ 2 * a)
      (cos_sq_add_sin_sq ((2 * (j : ℝ) + 1) * (π / (m : ℝ))))
    nlinarith only [hh]
  have hc : Convex ℝ (extra_prism_proj ⁻¹' Metric.closedBall 0 (circR m)) :=
    (convex_closedBall _ _).linear_preimage extra_prism_proj
  have hz := hp.2
  rw [prism_eq_convexHull hm] at hp
  have hr := convexHull_min hVert hc hp
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hr
  change p 0 ^ 2 + p 1 ^ 2 ≤ circR m ^ 2 ∧ |p 2| ≤ L / 2
  rw [← extra_prism_proj_sq]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) hR.le).2 hr, hz⟩

/-- Two upright circumscribed cylinders already fit at this side. -/
theorem cyl8_additional_prism_two {m : ℕ} (hm : 3 ≤ m) {L : ℝ}
    (hL : 2 * ((1 + 1 / √2) * circR m) ≤ L) :
    Fits (prism m L) cube 2 L := by
  have hR := extra_circR_pos hm
  exact cyl8_columns_at_height hR hL
    (fun _ hp => cyl8_cyl_box hR.le (cyl8_prism_subset_circumscribed_cylinder hm hp))
    (fun _ hp => cyl8_cyl_diag hR.le (cyl8_prism_subset_circumscribed_cylinder hm hp))

/-- At every height in the sufficient interval, the minimum two-piece side
    equals the height, both with proper placements and with reflections. -/
theorem cyl8_additional_prism_min {m : ℕ} (hm : 3 ≤ m) {L : ℝ}
    (hL : 2 * ((1 + 1 / √2) * circR m) ≤ L)
    (hmax : L ≤ cyl8LongThreshold (inr m)) :
    IsMinEdge (prism m L) cube 2 L ∧ IsMinEdgeRefl (prism m L) cube 2 L := by
  have hR := extra_circR_pos hm
  have h0 : 0 ≤ L := (by positivity : 0 ≤ 2 * ((1 + 1 / √2) * circR m)).trans hL
  have hf := cyl8_additional_prism_two hm hL
  have low (s : ℝ) (hs : 0 ≤ s) (f : FitsRefl (prism m L) cube 2 s) : L ≤ s := by
    obtain ⟨g, _, hinc, _⟩ := f
    exact cyl8_single_forces_length (inr_pos hm) h0 hmax hs (prism_cyl hm) (g 0) (hinc 0)
  exact ⟨⟨⟨h0, hf⟩, fun _ h => low _ h.1 h.2.fitsRefl⟩,
         ⟨⟨h0, hf.fitsRefl⟩, fun _ h => low _ h.1 h.2⟩⟩

/-- Exact capacity at that minimum, including at both interval endpoints. -/
theorem cyl8_additional_prism_capacity {m n : ℕ} (hm : 3 ≤ m) {L : ℝ}
    (hL : 2 * ((1 + 1 / √2) * circR m) ≤ L)
    (hmax : L ≤ cyl8LongThreshold (inr m)) :
    (Fits (prism m L) cube n L ↔ n ≤ 2) ∧ (FitsRefl (prism m L) cube n L ↔ n ≤ 2) := by
  have hR := extra_circR_pos hm
  have hr : inr m ≤ circR m := by
    rw [← circR_mul_cos hm]
    exact mul_le_of_le_one_right hR.le (cos_le_one _)
  have hLρ : inr m ≤ L / 2 := by
    have hn : 0 ≤ (1 / √2 : ℝ) * circR m := by positivity
    nlinarith only [hr, hL, hn]
  have hu := cyl8_fourth_capacity_upper (inr_pos hm) hLρ hmax (n := n) (prism_cyl hm)
  have hf := cyl8_additional_prism_two hm hL
  exact ⟨⟨fun h => hu h.fitsRefl, fun h => FitsWith.of_le h hf⟩,
         ⟨hu, fun h => Fits.fitsRefl (FitsWith.of_le h hf)⟩⟩

/-- The sufficient interval has positive length for every order at least
    seven. Neither this nor the preceding results assert onset optimality. -/
theorem cyl8_additional_prism_interval_nonempty {m : ℕ} (hm : 7 ≤ m) :
    2 * ((1 + 1 / √2) * circR m) < cyl8LongThreshold (inr m) := by
  have hm3 : 3 ≤ m := by omega
  have hmR : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have harg0 : 0 ≤ π / (m : ℝ) := by positivity
  have harg : π / (m : ℝ) ≤ 9 / 20 := by
    apply (div_le_iff₀ hmpos).2
    linarith [pi_lt_d2]
  have hargsq := (sq_le_sq₀ harg0 (by norm_num : 0 ≤ (9 : ℝ) / 20)).2 harg
  have hcos : (89 : ℝ) / 100 ≤ cos (π / (m : ℝ)) := by
    linarith [one_sub_sq_div_two_le_cos (x := π / (m : ℝ))]
  have hs2 : (7 : ℝ) / 5 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have hs3 : (173 : ℝ) / 100 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
  have hroot : (193 : ℝ) / 100 ≤ √(2 + √3) := le_sqrt_of_sq_le (by linarith)
  have hk : (1 + 1 / √2 : ℝ) ≤ 12 / 7 := by
    have hinv : (1 : ℝ) / √2 ≤ 5 / 7 := by
      apply (div_le_iff₀ (by positivity : 0 < √(2 : ℝ))).2
      linarith
    linarith
  have hc := mul_le_mul hcos hroot (by norm_num : 0 ≤ (193 : ℝ) / 100)
    (by positivity : 0 ≤ cos (π / (m : ℝ)))
  have hh : (1 + 1 / √2 : ℝ) < cos (π / (m : ℝ)) * √(2 + √3) := by linarith
  have hR := extra_circR_pos hm3
  have h := mul_lt_mul_of_pos_left hh (show 0 < 2 * circR m by positivity)
  rw [cyl8LongThreshold, ← circR_mul_cos hm3]
  nlinarith only [h]

#print axioms cyl8_prism_subset_circumscribed_cylinder
#print axioms cyl8_additional_prism_two
#print axioms cyl8_additional_prism_min
#print axioms cyl8_additional_prism_capacity
#print axioms cyl8_additional_prism_interval_nonempty

end
end PackLean.TS1
