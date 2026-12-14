import PackLean.NS5L.PtOk

/-!
# NS5L 段 2：十二角柱（m = 12）の数の挟み込み（2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。側面の法線 `(cos(kπ/6), sin(kπ/6))` の `10⁴` 倍の表 `trig12` と、
内接円の半径 `inr 12 = 1 + √3/2 ≈ 1.866025` の挟み込み。`cos(π/12)` は手元の Mathlib に無いので、
`inr_eq_half`（倍角）で `π/6` の値に直す。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

theorem sqrt3_bounds : (173205 : ℝ) / 100000 ≤ √3 ∧ √3 ≤ 173206 / 100000 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- 法線の挟み込みの表（`10⁴` 倍、下・上）。 -/
def cl12 : Fin 12 → ℤ := ![10000, 8660, 5000, 0, -5000, -8661, -10000, -8661, -5000, 0, 5000, 8660]
def cu12 : Fin 12 → ℤ := ![10000, 8661, 5000, 0, -5000, -8660, -10000, -8660, -5000, 0, 5000, 8661]
def sl12 : Fin 12 → ℤ := ![0, 5000, 8660, 10000, 8660, 5000, 0, -5000, -8661, -10000, -8661, -5000]
def su12 : Fin 12 → ℤ := ![0, 5000, 8661, 10000, 8661, 5000, 0, -5000, -8660, -10000, -8660, -5000]

theorem trig12 : TrigTab 12 cl12 cu12 sl12 su12 := by
  intro k
  have hang : 2 * π * ((k : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = ((k : ℕ) : ℝ) * (π / 6) := by push_cast; ring
  rw [hang]
  obtain ⟨l3, u3⟩ := sqrt3_bounds
  fin_cases k <;> simp [cl12, cu12, sl12, su12]
  · norm_num; constructor <;> linarith
  · rw [show (2 : ℝ) * (π / 6) = π / 3 by ring, cos_pi_div_three, sin_pi_div_three]
    norm_num; constructor <;> linarith
  · rw [show (3 : ℝ) * (π / 6) = π / 2 by ring]; simp
  · rw [show (4 : ℝ) * (π / 6) = π - π / 3 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_three,
      sin_pi_div_three]
    norm_num; constructor <;> linarith
  · rw [show (5 : ℝ) * (π / 6) = π - π / 6 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_six,
      sin_pi_div_six]
    norm_num; constructor <;> linarith
  · rw [show (6 : ℝ) * (π / 6) = π by ring]; simp
  · rw [show (7 : ℝ) * (π / 6) = π / 6 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_six,
      sin_pi_div_six]
    norm_num; constructor <;> linarith
  · rw [show (8 : ℝ) * (π / 6) = π / 3 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_three,
      sin_pi_div_three]
    norm_num; constructor <;> linarith
  · rw [show (9 : ℝ) * (π / 6) = π / 2 + π by ring, cos_add_pi, sin_add_pi]; simp
  · rw [show (10 : ℝ) * (π / 6) = 2 * π - π / 3 by ring, cos_two_pi_sub, sin_two_pi_sub,
      cos_pi_div_three, sin_pi_div_three]
    norm_num; constructor <;> linarith
  · rw [show (11 : ℝ) * (π / 6) = 2 * π - π / 6 by ring, cos_two_pi_sub, sin_two_pi_sub,
      cos_pi_div_six, sin_pi_div_six]
    norm_num; constructor <;> linarith

theorem inr12_eq : inr 12 = (1 + √3 / 2) / (2 * (1 / 2)) := by
  rw [inr_eq_half (by norm_num), show 2 * π / ((12 : ℕ) : ℝ) = π / 6 by push_cast; ring,
    cos_pi_div_six, sin_pi_div_six]

/-- `1.86602 ≤ inr 12`（`inr 12 = 1 + √3/2 ≈ 1.866025`）。 -/
theorem inr12_ge : (186602 : ℝ) / 100000 ≤ inr 12 := by
  rw [inr12_eq]
  obtain ⟨l3, u3⟩ := sqrt3_bounds
  norm_num
  linarith

theorem inr12_le : inr 12 ≤ (187 : ℝ) / 100 := by
  rw [inr12_eq]
  obtain ⟨l3, u3⟩ := sqrt3_bounds
  norm_num
  linarith

end

end PackLean.NS5L
