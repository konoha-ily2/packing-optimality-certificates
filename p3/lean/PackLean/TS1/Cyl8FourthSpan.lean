import PackLean.TS1.Cyl8Fourth

namespace PackLean.TS1

open Real

/-- In the fourth regime the transverse centre square is narrower than
`15/8` radii.  The bound leaves room for the planar three-point argument. -/
theorem cyl8_fourth_centre_span {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : L ≤ cyl8LongThreshold ρ) : L - 2 * ρ < (15 : ℝ) / 8 * ρ := by
  have h3sq : (√(3 : ℝ))^2 = 3 := by rw [Real.sq_sqrt (by norm_num)]
  have h3 : √(3 : ℝ) < 7 / 4 := by
    by_contra! hb
    have h := mul_nonneg (sub_nonneg.mpr hb)
      (show (0 : ℝ) ≤ √3 + 7 / 4 by positivity)
    nlinarith only [h, h3sq]
  have hsq : (√(2 + √(3 : ℝ)))^2 = 2 + √3 := by
    rw [Real.sq_sqrt (by positivity)]
  have hconst : 2 * √(2 + √(3 : ℝ)) < 31 / 8 := by
    by_contra! hb
    have h := mul_nonneg (sub_nonneg.mpr hb)
      (show (0 : ℝ) ≤ 2 * √(2 + √3) + 31 / 8 by positivity)
    nlinarith only [h, hsq, h3]
  unfold cyl8LongThreshold at hL
  nlinarith only [hL, mul_lt_mul_of_pos_right hconst hρ]

#print axioms cyl8_fourth_centre_span

end PackLean.TS1
