import PackLean.TS1.Cyl8Plateau
import PackLean.TS1.Cyl8ShortPlateau

namespace PackLean.TS1

open Real PackLean.Formal

noncomputable section

theorem cyl8_threshold_eq : 2 / (√3 + √2 : ℝ) = 2 * (√3 - √2) := by
  have e3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (div_eq_iff (by positivity : (√3 + √2 : ℝ) ≠ 0)).2
  nlinarith only [e3,e2]

theorem cyl8_s_at_low {ρ : ℝ} (h : 0 ≤ ρ) :
    max (2 * ρ) (2 * min (2 / (√3 + √2) * ρ) ((1 + 1 / √2) * ρ)) = 2 * ρ := by
  have h3 : (1 : ℝ) ≤ √3 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have h2 : (1 : ℝ) ≤ √2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hr : (2 : ℝ) / (√3 + √2) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  apply max_eq_left
  have h1 := mul_le_mul_of_nonneg_right hr h
  have h2 := min_le_left (2 / (√3 + √2) * ρ) ((1 + 1 / √2) * ρ)
  linarith

private theorem rho_le_kappa {ρ : ℝ} (h : 0 ≤ ρ) : ρ ≤ (1 + 1 / √2) * ρ := by
  calc
    ρ = 1 * ρ := by simp
    _ ≤ (1 + 1 / √2) * ρ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) h

theorem cyl8_s_at_rho {ρ : ℝ} (h : 0 ≤ ρ) :
    max (2 * ρ) (2 * min ρ ((1 + 1 / √2) * ρ)) = 2 * ρ := by
  rw [min_eq_left (rho_le_kappa h), max_self]

theorem cyl8_s_at_kappa {ρ : ℝ} (h : 0 ≤ ρ) :
    max (2 * ρ) (2 * min ((1 + 1 / √2) * ρ) ((1 + 1 / √2) * ρ)) =
      2 * ((1 + 1 / √2) * ρ) := by
  rw [min_self, max_eq_right (by linarith [rho_le_kappa h])]

theorem cyl8_s_at_upper {ρ : ℝ} (h : 0 ≤ ρ) :
    max (2 * ρ) (2 * min (2 * ((1 + 1 / √2) * ρ)) ((1 + 1 / √2) * ρ)) =
      2 * ((1 + 1 / √2) * ρ) := by
  have hk : 0 ≤ (1 + 1 / √2) * ρ := by positivity
  rw [min_eq_right (by linarith), max_eq_right (by linarith [rho_le_kappa h])]

/-- Boundary test importing the public-facing results, with a mirror-allowed claim. -/
example : IsMinEdgeRefl (cyl8Cylinder 1 (2 * (1 + 1 / √2))) cube 2 (2 * (1 + 1 / √2)) := by
  have hk : (0 : ℝ) ≤ 2 * (1 + 1 / √2) := by positivity
  have hshort : (2 * (√3 - √2) : ℝ) * 1 ≤ 2 * (1 + 1 / √2) := by
    rw [← cyl8_threshold_eq]
    have h3 : (1 : ℝ) ≤ √3 := by
      have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [Real.sqrt_nonneg (3 : ℝ)]
    have hp : (0 : ℝ) ≤ 1 / √2 := by positivity
    have hle : (2 : ℝ) / (√3 + √2) ≤ 2 :=
      (div_le_iff₀ (by positivity)).2 (by linarith [Real.sqrt_nonneg (2 : ℝ)])
    linarith
  have a := (cyl8_cylinder_min (ρ := 1) (L := 2 * (1 + 1 / √2))
    (by norm_num) hk hshort (by simp)).2
  have eq := cyl8_s_at_upper (ρ := 1) (by norm_num)
  simp only [mul_one] at a eq
  rw [eq] at a
  exact a

example : IsMinEdgeRefl (cyl8Cylinder 1 (1 + 1 / √2)) cube 4 (2 * (1 + 1 / √2)) := by
  simpa using (cyl8_cylinder_plateau (ρ := 1) (n := 4) (by norm_num) (by decide) (by decide)).2

#print axioms cyl8_threshold_eq
#print axioms cyl8_s_at_low
#print axioms cyl8_s_at_rho
#print axioms cyl8_s_at_kappa
#print axioms cyl8_s_at_upper

end
end PackLean.TS1
