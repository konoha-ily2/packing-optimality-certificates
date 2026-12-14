import PackLean.NS5L.PtOk

/-!
# NS5L 段 2：八角柱（m = 8）の数の挟み込み（2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。側面の法線 `(cos(kπ/4), sin(kπ/4))` の `10⁴` 倍の表 `trig8` と、
内接円の半径 `inr 8 = (1 + √2)/2 ≈ 1.207107` の挟み込み（`inr_eq_half` と `cos(π/4) = sin(π/4) = √2/2`）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

theorem sqrt2_bounds : (141421 : ℝ) / 100000 ≤ √2 ∧ √2 ≤ 141422 / 100000 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- 法線の挟み込みの表（`10⁴` 倍、下・上）。 -/
def cl8 : Fin 8 → ℤ := ![10000, 7071, 0, -7072, -10000, -7072, 0, 7071]
def cu8 : Fin 8 → ℤ := ![10000, 7072, 0, -7071, -10000, -7071, 0, 7072]
def sl8 : Fin 8 → ℤ := ![0, 7071, 10000, 7071, 0, -7072, -10000, -7072]
def su8 : Fin 8 → ℤ := ![0, 7072, 10000, 7072, 0, -7071, -10000, -7071]

theorem trig8 : TrigTab 8 cl8 cu8 sl8 su8 := by
  intro k
  have hang : 2 * π * ((k : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = ((k : ℕ) : ℝ) * (π / 4) := by push_cast; ring
  rw [hang]
  obtain ⟨l2, u2⟩ := sqrt2_bounds
  fin_cases k <;> simp [cl8, cu8, sl8, su8]
  · constructor <;> linarith
  · rw [show (2 : ℝ) * (π / 4) = π / 2 by ring]; simp
  · rw [show (3 : ℝ) * (π / 4) = π - π / 4 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_four,
      sin_pi_div_four]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [show (4 : ℝ) * (π / 4) = π by ring]; simp
  · rw [show (5 : ℝ) * (π / 4) = π / 4 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_four,
      sin_pi_div_four]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [show (6 : ℝ) * (π / 4) = π / 2 + π by ring, cos_add_pi, sin_add_pi]; simp
  · rw [show (7 : ℝ) * (π / 4) = 2 * π - π / 4 by ring, cos_two_pi_sub, sin_two_pi_sub,
      cos_pi_div_four, sin_pi_div_four]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem inr8_eq : inr 8 = (1 + √2 / 2) / (2 * (√2 / 2)) := by
  rw [inr_eq_half (by norm_num), show 2 * π / ((8 : ℕ) : ℝ) = π / 4 by push_cast; ring,
    cos_pi_div_four, sin_pi_div_four]

/-- `1.2071 ≤ inr 8`（`inr 8 = (1 + √2)/2 ≈ 1.207107`）。 -/
theorem inr8_ge : (120710 : ℝ) / 100000 ≤ inr 8 := by
  rw [inr8_eq]
  obtain ⟨l2, u2⟩ := sqrt2_bounds
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem inr8_le : inr 8 ≤ (121 : ℝ) / 100 := by
  rw [inr8_eq]
  obtain ⟨l2, u2⟩ := sqrt2_bounds
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end

end PackLean.NS5L
