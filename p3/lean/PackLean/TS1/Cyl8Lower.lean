import PackLean.TS1.CylSide

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise

/-- The middle and tall branches share a lower bound: keep the central cylinder
of height `min L ((1 + 1 / √2) * ρ)` in each of any two pieces. -/
theorem cyl8_two_lower_clipped {K : Set E3} {ρ L s : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hL : ρ ≤ L) (hn : 2 ≤ n)
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K)
    (hs : 0 ≤ s) (hf : FitsRefl K cube n s) :
    2 * min L ((1 + 1 / √2) * ρ) ≤ s := by
  have hk : ρ ≤ (1 + 1 / √2) * ρ := by
    calc
      ρ = 1 * ρ := by simp
      _ ≤ (1 + 1 / √2) * ρ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hρ.le
  apply cyl_two_lower hρ (le_min hL hk) (min_le_right _ _) _ hs
      (FitsWith.of_le hn hf)
  intro x hxy hz
  exact hcyl x hxy (hz.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))

/-- Short-branch scalar width bound, with the sharp normalized threshold. -/
theorem cyl8_short_width_scalar {t r : ℝ} (ht : 0 ≤ t)
    (ht3 : √3 * t ≤ 1) (hr : 2 * (√3 - √2) ≤ r) :
    1 ≤ √(1 - t ^ 2) + r * t / 2 := by
  let c : ℝ := √3 - √2
  have s3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 1 ≤ √(3 : ℝ) := by nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num))
  have hc1 : c ≤ 1 := by
    dsimp [c]
    nlinarith [Real.sqrt_nonneg (2 : ℝ), sq_nonneg (√(3 : ℝ) - √(2 : ℝ))]
  have ht1 : t ≤ 1 := (by
    calc
      t = 1 * t := by ring
      _ ≤ √3 * t := mul_le_mul_of_nonneg_right h3 ht
      _ ≤ 1 := ht3)
  have hct : c * t ≤ 1 := (mul_le_mul_of_nonneg_right hc1 ht).trans (by simpa using ht1)
  have hts : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hid : 1 + c ^ 2 = 2 * c * √3 := by dsimp [c]; nlinarith only [s2, s3]
  have hstep : (1 + c ^ 2) * t ≤ 2 * c := by
    rw [hid, mul_assoc]
    simpa using mul_le_mul_of_nonneg_left ht3 (by positivity : 0 ≤ 2 * c)
  have hsquare : (1 - c * t) ^ 2 ≤ 1 - t ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hstep ht]
  have hsqrt : 1 - c * t ≤ √(1 - t ^ 2) := by
    have hq := Real.sq_sqrt (sub_nonneg.mpr hts)
    nlinarith [Real.sqrt_nonneg (1 - t ^ 2)]
  have hrt : (2 * c) * t ≤ r * t := mul_le_mul_of_nonneg_right hr ht
  linarith

/-- A single placed piece containing a cylinder of sufficient height forces
cube edge at least its inscribed diameter, with arbitrary motion. -/
theorem cyl8_one_lower_short {K : Set E3} {ρ L s : ℝ} (hρ : 0 < ρ)
    (hL : 2 * (√3 - √2) * ρ ≤ L) (hs : 0 ≤ s)
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K)
    (g : Motion) (hin : g '' K ⊆ s • cube) : 2 * ρ ≤ s := by
  have hL0 : 0 ≤ L :=
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
      (Real.sqrt_le_sqrt (by norm_num)))) hρ.le).trans hL
  let R := rotMat g
  have hcol : R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 = 1 := rotMat_col_sq g 2
  have hi : ∃ i : Fin 3, R i 2 ^ 2 ≤ 1 / 3 := by
    by_contra! hn
    linarith [hn 0, hn 1, hn 2]
  obtain ⟨i, hi⟩ := hi
  let t := |R i 2|
  have ht3 : √3 * t ≤ 1 := by
    by_contra! h
    have hq := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1) h
    have hx : (√3 * t) ^ 2 = 3 * R i 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      simp [t, sq_abs]
    nlinarith only [hq, hx, hi]
  have hratio : 2 * (√3 - √2) ≤ L / ρ := (le_div_iff₀ hρ).2 hL
  have hwidth := mul_le_mul_of_nonneg_right
    (cyl8_short_width_scalar (abs_nonneg (R i 2)) ht3 hratio) hρ.le
  have hwidth' : ρ ≤ ρ * √(1 - R i 2 ^ 2) + L / 2 * |R i 2| := by
    have he : (√(1 - |R i 2| ^ 2) + (L / ρ) * |R i 2| / 2) * ρ =
        ρ * √(1 - R i 2 ^ 2) + L / 2 * |R i 2| := by
      rw [sq_abs]
      field_simp
      <;> ring
    simpa only [one_mul, he] using hwidth
  let v (e : ℝ) : E3 := WithLp.toLp 2
    ![-(e * (ρ * R i 0 / √(R i 0 ^ 2 + R i 1 ^ 2))),
      -(e * (ρ * R i 1 / √(R i 0 ^ 2 + R i 1 ^ 2))),
      -(e * (sg (R i 2) * (L / 2)))]
  have hv (e : ℝ) (he : e = 1 ∨ e = -1) : v e ∈ K := by
    have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    have hae : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
    have hsg : |sg (R i 2)| = 1 := by
      rcases sg_pm (R i 2) with hh | hh <;> rw [hh] <;> norm_num
    apply cyl_pt hcyl (row_mem e he2)
    rw [abs_neg, abs_mul, abs_mul, hae, hsg, abs_of_nonneg (by linarith : 0 ≤ L / 2)]
    simp
  have hproj (e : ℝ) : (g (v e)) i =
      g 0 i - e * (ρ * √(1 - R i 2 ^ 2) + L / 2 * |R i 2|) := by
    rw [motion_apply_coord, Fin.sum_univ_three]
    change R i 0 * (-(e * (ρ * R i 0 / √(R i 0 ^ 2 + R i 1 ^ 2)))) +
      R i 1 * (-(e * (ρ * R i 1 / √(R i 0 ^ 2 + R i 1 ^ 2)))) +
      R i 2 * (-(e * (sg (R i 2) * (L / 2)))) + g 0 i = _
    rw [row_val (rotMat_row_sq g i)]
    ring
  have ha := abs_le_of_mem_smul_cube hs (hin ⟨_, hv 1 (Or.inl rfl), rfl⟩) i
  have hb := abs_le_of_mem_smul_cube hs (hin ⟨_, hv (-1) (Or.inr rfl), rfl⟩) i
  rw [hproj, abs_le] at ha hb
  linarith only [ha.1, hb.2, hwidth']

/-- The complete CYL8 lower bound for any set containing the given cylinder.
No assumption on the piece's polygon order or on an upper bound for L is used. -/
theorem cyl8_lower {K : Set E3} {ρ L s : ℝ} {n : ℕ} (hρ : 0 < ρ)
    (hL : 2 * (√3 - √2) * ρ ≤ L) (hn : 2 ≤ n) (hs : 0 ≤ s)
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K)
    (hf : FitsRefl K cube n s) :
    max (2 * ρ) (2 * min L ((1 + 1 / √2) * ρ)) ≤ s := by
  have hshort : 2 * ρ ≤ s := by
    obtain ⟨g, _, hinc, _⟩ := hf
    have hn0 : 0 < n := by omega
    exact cyl8_one_lower_short hρ hL hs hcyl (g ⟨0, hn0⟩) (hinc ⟨0, hn0⟩)
  apply max_le hshort
  rcases le_total L ρ with h | h
  · have u : min L ((1 + 1 / √2) * ρ) ≤ ρ := (min_le_left _ _).trans h
    linarith
  · exact cyl8_two_lower_clipped hρ h hn hcyl hs hf

#print axioms cyl8_two_lower_clipped
#print axioms cyl8_short_width_scalar
#print axioms cyl8_one_lower_short
#print axioms cyl8_lower

end PackLean.TS1
