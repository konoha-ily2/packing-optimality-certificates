import PackLean.NS5L.ApTab
import PackLean.NS5L.Ap4Num

/-!
# NS5L 段 3：正五角反角柱（m = 5）の数（2026-12-04）

`cos(π/5) = (1+√5)/4` から `sin(π/5)² = (5−√5)/8`・`circR 5 ^ 2 = (5+√5)/10`・`antiH 5 ^ 2 = (5+√5)/10`、
したがって `antiH 5 = circR 5`（五角反角柱の頂点は正二十面体の頂点）。`cos(kπ/5)`・`sin(kπ/5)` の表 `trig10`、
`apPtOk` の表の挟み込み `ap5_tab`、木の定数の仮定、上界 `ap5_fits`（`|y₀| ≤ R` は面 0・5 から、
`|y₁|` は面 2 と 3、7 と 8 を足して `z` の項を消す）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

noncomputable section

theorem sq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrt5_b : (22360679774 : ℝ) / 10 ^ 10 ≤ √5 ∧ √5 ≤ 22360679775 / 10 ^ 10 := by
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith [sq5]

theorem c5 : cos (π / ((5 : ℕ) : ℝ)) = (1 + √5) / 4 := by
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, cos_pi_div_five]

theorem s5_sq : sin (π / ((5 : ℕ) : ℝ)) ^ 2 = (5 - √5) / 8 := by
  have := sin_sq_add_cos_sq (π / ((5 : ℕ) : ℝ))
  rw [c5] at this
  linear_combination this - (1 / 16 : ℝ) * sq5

theorem circR5_sq : circR 5 ^ 2 = (5 + √5) / 10 := by
  have hRs2 : circR 5 ^ 2 * sin (π / ((5 : ℕ) : ℝ)) ^ 2 = 1 / 4 := by
    rw [← mul_pow, circR_sin (by norm_num)]; norm_num
  linear_combination (1 / 20 : ℝ) * ((5 + √5) * (8 * hRs2 - 8 * circR 5 ^ 2 * s5_sq)
    + circR 5 ^ 2 * sq5)

theorem antiH5_sq : antiH 5 ^ 2 = (5 + √5) / 10 := by
  rw [antiH_sq (by norm_num), c5, circR5_sq]
  linear_combination (1 / 20 : ℝ) * sq5

/-- 五角反角柱の高さは外接円の半径に等しい。 -/
theorem antiH5_eq : antiH 5 = circR 5 := by
  have ha := (antiH_pos (m := 5) (by norm_num)).le
  have hb := circR_nonneg (m := 5) (by norm_num)
  have e : antiH 5 ^ 2 = circR 5 ^ 2 := antiH5_sq.trans circR5_sq.symm
  refine le_antisymm ?_ ?_
  · by_contra hc; push_neg at hc
    have := mul_lt_mul'' hc hc hb hb
    nlinarith
  · by_contra hc; push_neg at hc
    have := mul_lt_mul'' hc hc ha ha
    nlinarith

theorem inr5_eq : inr 5 = circR 5 * ((1 + √5) / 4) := by
  rw [← circR_mul_cos (by norm_num), c5]

theorem circR5_b : (8506508083 : ℝ) / 10 ^ 10 ≤ circR 5 ∧ circR 5 ≤ 8506508084 / 10 ^ 10 := by
  have hp := circR_nonneg (m := 5) (by norm_num)
  have hs := circR5_sq
  obtain ⟨l5, u5⟩ := sqrt5_b
  constructor
  · by_contra hc
    push_neg at hc
    have := mul_lt_mul'' hc hc hp hp
    nlinarith
  · by_contra hc
    push_neg at hc
    have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
    nlinarith

/-- 法線の挟み込みの表（`10⁴ cos(kπ/5)`・`10⁴ sin(kπ/5)`、下・上）。 -/
def cl10 : Fin 10 → ℤ := ![10000, 8090, 3090, -3091, -8091, -10000, -8091, -3091, 3090, 8090]
def cu10 : Fin 10 → ℤ := ![10000, 8091, 3091, -3090, -8090, -10000, -8090, -3090, 3091, 8091]
def sl10 : Fin 10 → ℤ := ![0, 5877, 9510, 9510, 5877, 0, -5878, -9511, -9511, -5878]
def su10 : Fin 10 → ℤ := ![0, 5878, 9511, 9511, 5878, 0, -5877, -9510, -9510, -5877]

theorem trig10 : TrigTab 10 cl10 cu10 sl10 su10 := by
  intro k
  have hang : 2 * π * ((k : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = ((k : ℕ) : ℝ) * (π / 5) := by push_cast; ring
  rw [hang]
  obtain ⟨l5, u5⟩ := sqrt5_bounds
  have c1 := cos_pi_div_five
  have c2 := cos_2pi5
  obtain ⟨s2l, s2u⟩ := sin_2pi5_bounds
  obtain ⟨s4l, s4u⟩ := sin_4pi5_bounds
  have e1 : sin (π / 5) = sin (4 * π / 5) := by rw [← sin_pi_sub]; congr 1; ring
  fin_cases k <;> simp [cl10, cu10, sl10, su10]
  · rw [e1]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [show (2 : ℝ) * (π / 5) = 2 * π / 5 by ring, c2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [show (3 : ℝ) * (π / 5) = π - 2 * π / 5 by ring, cos_pi_sub, sin_pi_sub, c2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [show (4 : ℝ) * (π / 5) = 4 * π / 5 by ring, cos_4pi5]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [show (5 : ℝ) * (π / 5) = π by ring]; simp
  · rw [show (6 : ℝ) * (π / 5) = π / 5 + π by ring, cos_add_pi, sin_add_pi, c1, e1]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [show (7 : ℝ) * (π / 5) = 2 * π / 5 + π by ring, cos_add_pi, sin_add_pi, c2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [show (8 : ℝ) * (π / 5) = 2 * π - 2 * π / 5 by ring, cos_two_pi_sub, sin_two_pi_sub, c2]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [show (9 : ℝ) * (π / 5) = 2 * π - π / 5 by ring, cos_two_pi_sub, sin_two_pi_sub, c1, e1]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- 表（`10⁴` 倍）の挟み込み。 -/
theorem ap5_tab : ApTabOk 5 10000 ⟨9822, 9823⟩ ⟨1875, 1876⟩ ⟨8506, 8507⟩ ⟨1624, 1625⟩ 6545
    (csOf cl10 cu10 sl10 su10) := by
  obtain ⟨l5, u5⟩ := sqrt5_b
  obtain ⟨l3, u3⟩ := sqrt3_b
  obtain ⟨lr, ur⟩ := circR5_b
  have h3 : (0 : ℝ) < √3 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, hcs_of_trig (m := 5) (by norm_num) (by norm_num) trig10⟩
  · show ((9822 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * apA 5 ∧ ((10000 : ℤ) : ℝ) * apA 5 ≤ ((9823 : ℤ) : ℝ)
    rw [apA, antiH5_eq]
    push_cast
    constructor
    · rw [mul_div_assoc', le_div_iff₀ h3]; nlinarith
    · rw [mul_div_assoc', div_le_iff₀ h3]; nlinarith
  · show ((1875 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * apBb 5 ∧ ((10000 : ℤ) : ℝ) * apBb 5 ≤ ((1876 : ℤ) : ℝ)
    rw [apBb, inr5_eq]
    push_cast
    constructor
    · rw [mul_div_assoc', le_div_iff₀ h3]; nlinarith
    · rw [mul_div_assoc', div_le_iff₀ h3]; nlinarith
  · show ((8506 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * antiH 5 ∧ ((10000 : ℤ) : ℝ) * antiH 5 ≤ ((8507 : ℤ) : ℝ)
    rw [antiH5_eq]
    push_cast
    constructor <;> linarith
  · show ((1624 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * (circR 5 - inr 5) ∧
      ((10000 : ℤ) : ℝ) * (circR 5 - inr 5) ≤ ((1625 : ℤ) : ℝ)
    rw [inr5_eq]
    push_cast
    constructor <;> nlinarith
  · show ((6545 : ℤ) : ℝ) ≤ ((10000 : ℤ) : ℝ) * apB 5
    rw [apB, antiH5_eq, inr5_eq]
    push_cast
    nlinarith [mul_le_mul lr lr (by norm_num) (circR_nonneg (m := 5) (by norm_num))]

/-- `h ≤ 17/10·ρ`（`h ≈ 0.8507`、`ρ ≈ 0.6882`）。 -/
theorem ap5_cap : antiH 5 ≤ 17 / 10 * inr 5 := by
  rw [antiH5_eq]; linarith [circR5_b.2, inr5_ge]

/-- 面の高さ `apD 5 ≈ 0.755761` の下界。 -/
theorem ap5_apD : (7557 : ℝ) / 10000 ≤ apD 5 := by
  obtain ⟨l5, u5⟩ := sqrt5_b
  obtain ⟨l3, u3⟩ := sqrt3_b
  obtain ⟨lr, ur⟩ := circR5_b
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [apD, apB, antiH5_eq, inr5_eq, le_div_iff₀ h3]
  nlinarith [mul_le_mul lr lr (by norm_num) (circR_nonneg (m := 5) (by norm_num))]

/-- 駒の点は `|y₀| ≤ R = h`（面 0・5）、`|y₁| ≤ h`（面 2・3 の和と 7・8 の和）。 -/
theorem ap5_xy : ∀ y ∈ antiprism 5, |y 0| ≤ antiH 5 ∧ |y 1| ≤ antiH 5 := by
  intro y hy
  have f0 := ap_horiz (by norm_num) hy 0
  have f5 := ap_horiz (by norm_num) hy 5
  push_cast at f0 f5
  rw [show π * 5 / 5 = π by ring] at f5
  simp at f0 f5
  refine ⟨abs_le.2 ⟨by rw [antiH5_eq]; linarith, by rw [antiH5_eq]; linarith⟩, ?_⟩
  rw [mem_antiprism_iff (by norm_num)] at hy
  obtain ⟨h2, hk⟩ := hy
  have f2 := hk 2
  have f3 := hk 3
  have f7 := hk 7
  have f8 := hk 8
  unfold apF apB at f2 f3 f7 f8
  push_cast at f2 f3 f7 f8
  rw [show π * 2 / 5 = 2 * π / 5 by ring] at f2
  rw [show π * 3 / 5 = π - 2 * π / 5 by ring, cos_pi_sub, sin_pi_sub] at f3
  rw [show π * 7 / 5 = 2 * π / 5 + π by ring, cos_add_pi, sin_add_pi] at f7
  rw [show π * 8 / 5 = 2 * π - 2 * π / 5 by ring, cos_two_pi_sub, sin_two_pi_sub] at f8
  norm_num at f2 f3 f7 f8
  have hh := antiH_pos (m := 5) (by norm_num)
  obtain ⟨sl, su⟩ := sin_2pi5_bounds
  have hup : antiH 5 * (sin (2 * π / 5) * y 1) ≤ antiH 5 * ((circR 5 + inr 5) / 2) := by linarith
  have hdn : antiH 5 * (sin (2 * π / 5) * (-y 1)) ≤ antiH 5 * ((circR 5 + inr 5) / 2) := by linarith
  have u := le_of_mul_le_mul_left hup hh
  have d := le_of_mul_le_mul_left hdn hh
  have hK : (circR 5 + inr 5) / 2 ≤ 7695 / 10000 := by
    rw [inr5_eq]; nlinarith [circR5_b.2, sqrt5_b.2, circR_nonneg (m := 5) (by norm_num)]
  have hr := circR5_b.1
  rw [antiH5_eq, abs_le]
  constructor
  · rcases le_total 0 (y 1) with hy1 | hy1
    · linarith
    · nlinarith
  · rcases le_total (y 1) 0 with hy1 | hy1
    · linarith
    · nlinarith

/-- **上界**：辺 `2h` の立方体に 2 個入る。 -/
theorem ap5_fits : Fits (antiprism 5) cube 2 (2 * antiH 5) :=
  antiprism_fits_two_stack (by norm_num) ap5_xy

end

end PackLean.NS5L
