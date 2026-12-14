import PackLean.NS5L.ApTab
import PackLean.NS5L.Oct

/-!
# NS5L 段 3：正四角反角柱（m = 4）の数（2026-12-04）

`cos(π/4) = sin(π/4) = √2/2` から `circR 4 = √2/2`・`inr 4 = 1/2`・`antiH 4 ^ 2 = √2/2`。
`apPtOk` の表（`10⁴` 倍）の挟み込み `ap4_tab`、木の定数の仮定（`h ≤ 0.85 = 17/10·inr 4`、`D·h ≤ c`、`h_tree ≤ D·apD`）、
上界 `ap4_fits`（`R = √2/2 ≤ h`、面 0・2・4・6 の向きは軸に沿う）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

noncomputable section

theorem c4 : cos (π / ((4 : ℕ) : ℝ)) = √2 / 2 := by
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, cos_pi_div_four]

theorem s4 : sin (π / ((4 : ℕ) : ℝ)) = √2 / 2 := by
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, sin_pi_div_four]

theorem sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sqrt2_b : (14142135623 : ℝ) / 10 ^ 10 ≤ √2 ∧ √2 ≤ 14142135624 / 10 ^ 10 := by
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith [sq2]

theorem sqrt3_b : (17320508075 : ℝ) / 10 ^ 10 ≤ √3 ∧ √3 ≤ 17320508076 / 10 ^ 10 := by
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith [sq3]

theorem circR4 : circR 4 = √2 / 2 := by
  have h0 : 0 < √2 := by positivity
  rw [circR, s4]
  field_simp
  linarith [sq2]

theorem inr4 : inr 4 = 1 / 2 := by
  rw [← circR_mul_cos (by norm_num), circR4, c4]
  linear_combination (1 / 4 : ℝ) * sq2

theorem antiH4_sq : antiH 4 ^ 2 = √2 / 2 := by
  rw [antiH_sq (by norm_num), circR4, c4]
  linear_combination (-1 / 2 + √2 / 4) * sq2

theorem antiH4_b : (8408964152 : ℝ) / 10 ^ 10 ≤ antiH 4 ∧ antiH 4 ≤ 8408964153 / 10 ^ 10 := by
  have hp := (antiH_pos (by norm_num : 3 ≤ 4)).le
  have hs := antiH4_sq
  obtain ⟨l2, u2⟩ := sqrt2_b
  constructor
  · by_contra hc
    push_neg at hc
    have := mul_lt_mul'' hc hc hp hp
    nlinarith
  · by_contra hc
    push_neg at hc
    have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
    nlinarith

/-- 表（`10⁴` 倍）の挟み込み。 -/
theorem ap4_tab : ApTabOk 4 10000 ⟨9709, 9710⟩ ⟨2391, 2392⟩ ⟨8408, 8409⟩ ⟨2071, 2072⟩ 5075
    (csOf cl8 cu8 sl8 su8) := by
  obtain ⟨l2, u2⟩ := sqrt2_b
  obtain ⟨l3, u3⟩ := sqrt3_b
  obtain ⟨lh, uh⟩ := antiH4_b
  have h3 : (0 : ℝ) < √3 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, hcs_of_trig (m := 4) (by norm_num) (by norm_num) trig8⟩
  · show ((9709 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * apA 4 ∧ ((10000 : ℤ) : ℝ) * apA 4 ≤ ((9710 : ℤ) : ℝ)
    rw [apA]
    push_cast
    constructor
    · rw [mul_div_assoc', le_div_iff₀ h3]; nlinarith
    · rw [mul_div_assoc', div_le_iff₀ h3]; nlinarith
  · show ((2391 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * apBb 4 ∧ ((10000 : ℤ) : ℝ) * apBb 4 ≤ ((2392 : ℤ) : ℝ)
    rw [apBb, circR4, inr4]
    push_cast
    constructor
    · rw [mul_div_assoc', le_div_iff₀ h3]; nlinarith
    · rw [mul_div_assoc', div_le_iff₀ h3]; nlinarith
  · show ((8408 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * antiH 4 ∧ ((10000 : ℤ) : ℝ) * antiH 4 ≤ ((8409 : ℤ) : ℝ)
    push_cast
    constructor <;> linarith
  · show ((2071 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * (circR 4 - inr 4) ∧
      ((10000 : ℤ) : ℝ) * (circR 4 - inr 4) ≤ ((2072 : ℤ) : ℝ)
    rw [circR4, inr4]
    push_cast
    constructor <;> linarith
  · show ((5075 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * apB 4
    rw [apB, circR4, inr4]
    push_cast
    nlinarith

/-- `h ≤ 17/10·ρ`（ふたの補題の条件、`h ≈ 0.8409 ≤ 0.85`）。 -/
theorem ap4_cap : antiH 4 ≤ 17 / 10 * inr 4 := by
  rw [inr4]; linarith [antiH4_b.2]

/-- 面の高さ `apD 4 = h (R + ρ)/√3 ≈ 0.58604` の下界。 -/
theorem ap4_apD : (5860 : ℝ) / 10000 ≤ apD 4 := by
  obtain ⟨l2, u2⟩ := sqrt2_b
  obtain ⟨l3, u3⟩ := sqrt3_b
  obtain ⟨lh, uh⟩ := antiH4_b
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [apD, apB, circR4, inr4, le_div_iff₀ h3]
  nlinarith

/-- 駒の点は `|y₀|, |y₁| ≤ R = √2/2 ≤ h`。 -/
theorem ap4_xy : ∀ y ∈ antiprism 4, |y 0| ≤ antiH 4 ∧ |y 1| ≤ antiH 4 := by
  intro y hy
  have hR : circR 4 ≤ antiH 4 := by rw [circR4]; linarith [sqrt2_b.2, antiH4_b.1]
  have f0 := ap_horiz (by norm_num) hy 0
  have f2 := ap_horiz (by norm_num) hy 2
  have f4 := ap_horiz (by norm_num) hy 4
  have f6 := ap_horiz (by norm_num) hy 6
  push_cast at f0 f2 f4 f6
  rw [show π * 2 / 4 = π / 2 by ring] at f2
  rw [show π * 4 / 4 = π by ring] at f4
  rw [show π * 6 / 4 = π / 2 + π by ring, cos_add_pi, sin_add_pi] at f6
  simp at f0 f2 f4 f6
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **上界**：辺 `2h` の立方体に 2 個入る。 -/
theorem ap4_fits : Fits (antiprism 4) cube 2 (2 * antiH 4) :=
  antiprism_fits_two_stack (by norm_num) ap4_xy

end

end PackLean.NS5L
