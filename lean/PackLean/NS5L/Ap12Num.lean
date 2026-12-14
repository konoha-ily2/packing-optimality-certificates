import PackLean.NS5L.ApWidth
import PackLean.NS5L.ApPt0
import PackLean.NS5L.Ap12PlateauUpper

/-!
# NS5L：ap12（正十二角反角柱）の数（2026-12-07、課題 NS5La12）

設計 `plan/NS5L_design.md` 31.3・34.6 の 4・35 節。`Ap8Num.lean` の写しで、`√2` の所が `√3` になる
（`c = cos(π/12)`、`c² = (2 + √3)/4`。入れ子の根号は開かず、`c`・`√2`・`√3` の有理数の囲みで入れる）。

* `R² = 2 + √3`（`R = circR 12`）、`h² = 1 − 2(2 + √3)(1 − c)`（`h = antiH 12`）、`ρ = R c`。
* `C² = (1 + c)/2`（`C = cos(π/24)`）、`(h/2R)² = (1 − c)(c + 1/2)`。
* 表 `cs12`（`10⁶` 倍、24 個）と、駒の座標のままの点の表 `ap12_tab`（`ApPt0.apPtOk0`、ふたの木）、
  面 0 を x 軸に向けた点の表 `ap12_tabK`（`ApPt.apPtOk`、側面の木）。
* 帯の数の部分 `num`（`T ≤ 19/50`）と幅 `width`：単位の向き `(x, y, S)` の `|S| ≤ 19/50` なら頂点の組の幅が
  `s* = 2 R cos(π/24)` 以上。31.3 の `ap_valleyH`・`exists_near_dir`・`ap12_band` の代わり（`ApW.ap_width`）。
* 木の `c` との関係 `RC_le`（`R C ≤ 32133979/2²⁴`、余裕 10⁻⁵）、面の高さ `apD_ge`、上界 `ap12_fits`。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open scoped Pointwise

noncomputable section

namespace Ap12

theorem e12 : ((12 : ℕ) : ℝ) = 12 := by norm_num

theorem sq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sqrt2_b : 141421356 / 100000000 ≤ √2 ∧ √2 ≤ 141421357 / 100000000 := by
  have h2 := sq2
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- `√3` の 9 桁の囲み。 -/
theorem sqrt3_b : 173205080 / 100000000 ≤ √3 ∧ √3 ≤ 173205081 / 100000000 := by
  have h2 := sq3
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- `c = cos(π/12)`：`c² = (2 + √3)/4`。 -/
theorem c_sq : cos (π / 12) ^ 2 = (2 + √3) / 4 := by
  rw [Real.cos_sq, show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six]
  ring

theorem c_pos : 0 < cos (π / 12) := by
  have hp := pi_pos
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem s_pos : 0 < sin (π / 12) := by
  have hp := pi_pos
  exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

theorem s_sq : sin (π / 12) ^ 2 = (2 - √3) / 4 := by
  have := sin_sq_add_cos_sq (π / 12)
  rw [c_sq] at this
  linarith

/-- `c` の 8 桁の囲み。 -/
theorem c_b : 96592582 / 100000000 ≤ cos (π / 12) ∧ cos (π / 12) ≤ 96592583 / 100000000 := by
  obtain ⟨l3, u3⟩ := sqrt3_b
  have hp := c_pos
  have h := c_sq
  constructor
  · apply ApW.sq_le_imp hp.le
    rw [h]; nlinarith
  · apply ApW.sq_le_imp (by norm_num)
    rw [h]; nlinarith

/-- `sin(π/12)` の 6 桁の囲み。 -/
theorem s_b : 258819 / 1000000 ≤ sin (π / 12) ∧ sin (π / 12) ≤ 258820 / 1000000 := by
  obtain ⟨l3, u3⟩ := sqrt3_b
  have hp := s_pos
  have h := s_sq
  constructor
  · apply ApW.sq_le_imp hp.le
    rw [h]; nlinarith
  · apply ApW.sq_le_imp (by norm_num)
    rw [h]; nlinarith

theorem cos12 : cos (π / (12 : ℕ)) = cos (π / 12) := by rw [e12]
theorem sin12 : sin (π / (12 : ℕ)) = sin (π / 12) := by rw [e12]

theorem R_pos : 0 < circR 12 := ApW.circR_pos (by norm_num)

theorem R_sin : circR 12 * sin (π / 12) = 1 / 2 := by
  have := circR_sin (m := 12) (by norm_num)
  rwa [sin12] at this

/-- `R² = 2 + √3`。 -/
theorem R_sq : circR 12 ^ 2 = 2 + √3 := by
  have h : (circR 12 * sin (π / 12)) ^ 2 = (1 / 2) ^ 2 := by rw [R_sin]
  rw [mul_pow, s_sq] at h
  have hR2 : circR 12 ^ 2 * (2 - √3) = 1 := by linarith
  linear_combination (2 + √3) * hR2 + (circR 12 ^ 2) * sq3

theorem R_b : 1931851 / 1000000 ≤ circR 12 ∧ circR 12 ≤ 1931852 / 1000000 := by
  obtain ⟨l3, u3⟩ := sqrt3_b
  have hp := R_pos
  have h := R_sq
  constructor
  · apply ApW.sq_le_imp hp.le
    rw [h]; nlinarith
  · apply ApW.sq_le_imp (by norm_num)
    rw [h]; nlinarith

theorem inr12 : inr 12 = circR 12 * cos (π / 12) := by
  rw [← circR_mul_cos (m := 12) (by norm_num), cos12]

theorem H_pos : 0 < antiH 12 := antiH_pos (by norm_num)

/-- `h² = 1 − 2(2 + √3)(1 − c)`。 -/
theorem H_sq : antiH 12 ^ 2 = 1 - 2 * ((2 + √3) * (1 - cos (π / 12))) := by
  rw [antiH_sq (by norm_num), R_sq, cos12]
  ring

theorem H_b : 863519 / 1000000 ≤ antiH 12 ∧ antiH 12 ≤ 863521 / 1000000 := by
  obtain ⟨l3, u3⟩ := sqrt3_b
  obtain ⟨cl, cu⟩ := c_b
  have hp := H_pos
  have h := H_sq
  have p1 : (2 + √3) * (1 - cos (π / 12))
      ≤ (2 + 173205081 / 100000000) * (1 - 96592582 / 100000000) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have p2 : (2 + 173205080 / 100000000) * (1 - 96592583 / 100000000)
      ≤ (2 + √3) * (1 - cos (π / 12)) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  constructor
  · apply ApW.sq_le_imp hp.le
    rw [h]; nlinarith
  · apply ApW.sq_le_imp (by norm_num)
    rw [h]; nlinarith

/-! ## 表（`10⁶` 倍） -/

/-- `10⁶ cos(jπ/12)`・`10⁶ sin(jπ/12)` の囲み（`j = 0, …, 23`）。 -/
def cs12 : List (Iv × Iv) :=
  [(⟨1000000, 1000000⟩, ⟨0, 0⟩), (⟨965925, 965926⟩, ⟨258819, 258820⟩),
   (⟨866025, 866026⟩, ⟨500000, 500000⟩), (⟨707106, 707107⟩, ⟨707106, 707107⟩),
   (⟨500000, 500000⟩, ⟨866025, 866026⟩), (⟨258819, 258820⟩, ⟨965925, 965926⟩),
   (⟨0, 0⟩, ⟨1000000, 1000000⟩), (⟨-258820, -258819⟩, ⟨965925, 965926⟩),
   (⟨-500000, -500000⟩, ⟨866025, 866026⟩), (⟨-707107, -707106⟩, ⟨707106, 707107⟩),
   (⟨-866026, -866025⟩, ⟨500000, 500000⟩), (⟨-965926, -965925⟩, ⟨258819, 258820⟩),
   (⟨-1000000, -1000000⟩, ⟨0, 0⟩), (⟨-965926, -965925⟩, ⟨-258820, -258819⟩),
   (⟨-866026, -866025⟩, ⟨-500000, -500000⟩), (⟨-707107, -707106⟩, ⟨-707107, -707106⟩),
   (⟨-500000, -500000⟩, ⟨-866026, -866025⟩), (⟨-258820, -258819⟩, ⟨-965926, -965925⟩),
   (⟨0, 0⟩, ⟨-1000000, -1000000⟩), (⟨258819, 258820⟩, ⟨-965926, -965925⟩),
   (⟨500000, 500000⟩, ⟨-866026, -866025⟩), (⟨707106, 707107⟩, ⟨-707107, -707106⟩),
   (⟨866025, 866026⟩, ⟨-500000, -500000⟩), (⟨965925, 965926⟩, ⟨-258820, -258819⟩)]

local macro "ap12fin" : tactic =>
  `(tactic| (simp only [cs12, List.getD_cons_zero, List.getD_cons_succ, IvMem]; push_cast;
             refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith))

theorem ap12_cs : ∀ j : ℕ, j < 2 * 12 →
    IvMem (((1000000 : ℤ) : ℝ) * cos (π * (j : ℝ) / (12 : ℕ))) (cs12.getD j ivZ2).1 ∧
    IvMem (((1000000 : ℤ) : ℝ) * sin (π * (j : ℝ) / (12 : ℕ))) (cs12.getD j ivZ2).2 := by
  intro j hj
  obtain ⟨cl, cu⟩ := c_b
  obtain ⟨sl, su⟩ := s_b
  obtain ⟨l2, u2⟩ := sqrt2_b
  obtain ⟨l3, u3⟩ := sqrt3_b
  have c4 := cos_pi_div_four
  have s4 := sin_pi_div_four
  have c6 := cos_pi_div_six
  have s6 := sin_pi_div_six
  have c3 := cos_pi_div_three
  have s3 := sin_pi_div_three
  interval_cases j
  · rw [show π * ((0 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 0 by push_cast; ring, cos_zero, sin_zero]
    ap12fin
  · rw [show π * ((1 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 12 by push_cast; ring]
    ap12fin
  · rw [show π * ((2 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 6 by push_cast; ring, c6, s6]
    ap12fin
  · rw [show π * ((3 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 4 by push_cast; ring, c4, s4]
    ap12fin
  · rw [show π * ((4 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 3 by push_cast; ring, c3, s3]
    ap12fin
  · rw [show π * ((5 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 2 - π / 12 by push_cast; ring, cos_pi_div_two_sub, sin_pi_div_two_sub]
    ap12fin
  · rw [show π * ((6 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 2 by push_cast; ring, cos_pi_div_two, sin_pi_div_two]
    ap12fin
  · rw [show π * ((7 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 12 + π / 2 by push_cast; ring, cos_add_pi_div_two, sin_add_pi_div_two]
    ap12fin
  · rw [show π * ((8 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 6 + π / 2 by push_cast; ring, cos_add_pi_div_two, sin_add_pi_div_two, c6, s6]
    ap12fin
  · rw [show π * ((9 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 4 + π / 2 by push_cast; ring, cos_add_pi_div_two, sin_add_pi_div_two, c4, s4]
    ap12fin
  · rw [show π * ((10 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 3 + π / 2 by push_cast; ring, cos_add_pi_div_two, sin_add_pi_div_two, c3, s3]
    ap12fin
  · rw [show π * ((11 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π - π / 12 by push_cast; ring, cos_pi_sub, sin_pi_sub]
    ap12fin
  · rw [show π * ((12 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π by push_cast; ring, cos_pi, sin_pi]
    ap12fin
  · rw [show π * ((13 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 12 + π by push_cast; ring, cos_add_pi, sin_add_pi]
    ap12fin
  · rw [show π * ((14 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 6 + π by push_cast; ring, cos_add_pi, sin_add_pi, c6, s6]
    ap12fin
  · rw [show π * ((15 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 4 + π by push_cast; ring, cos_add_pi, sin_add_pi, c4, s4]
    ap12fin
  · rw [show π * ((16 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 3 + π by push_cast; ring, cos_add_pi, sin_add_pi, c3, s3]
    ap12fin
  · rw [show π * ((17 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = (π / 2 - π / 12) + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_pi_div_two_sub, sin_pi_div_two_sub]
    ap12fin
  · rw [show π * ((18 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = π / 2 + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two]
    ap12fin
  · rw [show π * ((19 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = (π / 12 + π / 2) + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two]
    ap12fin
  · rw [show π * ((20 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = (π / 6 + π / 2) + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two, c6, s6]
    ap12fin
  · rw [show π * ((21 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = (π / 4 + π / 2) + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two, c4, s4]
    ap12fin
  · rw [show π * ((22 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = (π / 3 + π / 2) + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two, c3, s3]
    ap12fin
  · rw [show π * ((23 : ℕ) : ℝ) / ((12 : ℕ) : ℝ) = 2 * π - π / 12 by push_cast; ring, cos_two_pi_sub, sin_two_pi_sub]
    ap12fin

/-- `R (1 − c)`・`R (1 + c)`・`h R (1 + c)` の囲み。 -/
theorem prods : 1931851 / 1000000 * (1 - 96592583 / 100000000) ≤ circR 12 * (1 - cos (π / 12)) ∧
    circR 12 * (1 - cos (π / 12)) ≤ 1931852 / 1000000 * (1 - 96592582 / 100000000) ∧
    863519 / 1000000 * (1931851 / 1000000 * (1 + 96592582 / 100000000))
      ≤ antiH 12 * (circR 12 * (1 + cos (π / 12))) := by
  obtain ⟨cl, cu⟩ := c_b
  obtain ⟨rl, ru⟩ := R_b
  obtain ⟨hl, hu⟩ := H_b
  have hR := R_pos
  have hH := H_pos
  have q3 : 1931851 / 1000000 * (1 + 96592582 / 100000000) ≤ circR 12 * (1 + cos (π / 12)) :=
    mul_le_mul rl (by linarith) (by norm_num) hR.le
  exact ⟨mul_le_mul rl (by linarith) (by norm_num) hR.le,
    mul_le_mul ru (by linarith) (by linarith) (by norm_num),
    mul_le_mul hl q3 (by norm_num) hH.le⟩

/-- 表（`10⁶` 倍、駒の座標のまま）の挟み込み。 -/
theorem ap12_tab : ApTab0 12 1000000 ⟨863519, 863521⟩ ⟨65825, 65827⟩ 1639765 cs12 := by
  obtain ⟨hl, hu⟩ := H_b
  obtain ⟨q1, q2, q4⟩ := prods
  refine ⟨?_, ?_, ?_, ap12_cs⟩
  · change ((863519 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * antiH 12 ∧
      ((1000000 : ℤ) : ℝ) * antiH 12 ≤ ((863521 : ℤ) : ℝ)
    push_cast
    constructor <;> linarith
  · change ((65825 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * (circR 12 - inr 12) ∧
      ((1000000 : ℤ) : ℝ) * (circR 12 - inr 12) ≤ ((65827 : ℤ) : ℝ)
    rw [inr12]
    push_cast
    constructor <;> linarith
  · change ((1639765 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * apB 12
    rw [apB, inr12]
    push_cast
    linarith

/-- 表（`10⁶` 倍、面 0 を x 軸に向けた `apK 12`）の挟み込み。 -/
theorem ap12_tabK : ApTabOk 12 1000000 ⟨997105, 997109⟩ ⟨76007, 76011⟩ ⟨863519, 863521⟩
    ⟨65825, 65827⟩ 1639765 cs12 := by
  obtain ⟨l3, u3⟩ := sqrt3_b
  obtain ⟨hl, hu⟩ := H_b
  obtain ⟨q1, q2, q4⟩ := prods
  have h3 : (0 : ℝ) < √3 := by positivity
  have t := ap12_tab
  refine ⟨?_, ?_, t.hH, t.hC, t.hBlo, ap12_cs⟩
  · show ((997105 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * apA 12 ∧
      ((1000000 : ℤ) : ℝ) * apA 12 ≤ ((997109 : ℤ) : ℝ)
    rw [apA]
    push_cast
    constructor
    · rw [mul_div_assoc', le_div_iff₀ h3]; nlinarith
    · rw [mul_div_assoc', div_le_iff₀ h3]; nlinarith
  · show ((76007 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * apBb 12 ∧
      ((1000000 : ℤ) : ℝ) * apBb 12 ≤ ((76011 : ℤ) : ℝ)
    rw [apBb, inr12]
    push_cast
    constructor
    · rw [mul_div_assoc', le_div_iff₀ h3]; nlinarith
    · rw [mul_div_assoc', div_le_iff₀ h3]; nlinarith

/-- 面の高さ `apD 12 = h (R + ρ)/√3 ≈ 1.89345` の下界。 -/
theorem apD_ge : (18934 : ℝ) / 10000 ≤ apD 12 := by
  obtain ⟨l3, u3⟩ := sqrt3_b
  obtain ⟨q1, q2, q4⟩ := prods
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [apD, apB, inr12, le_div_iff₀ h3]
  nlinarith

/-! ## 帯の数の部分 -/

theorem C_pos : 0 < cos (π / (12 : ℕ) / 2) := by
  have hp := pi_pos
  rw [e12]
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- `cos²(π/24) = (1 + c)/2`。 -/
theorem C_sq : cos (π / (12 : ℕ) / 2) ^ 2 = 1 / 2 + cos (π / 12) / 2 := by
  rw [Real.cos_sq, show 2 * (π / (12 : ℕ) / 2) = π / 12 by rw [e12]; ring]

/-- `(h/2R)² = (1 − c)(c + 1/2)`。 -/
theorem hp_sq : (antiH 12 / (2 * circR 12)) ^ 2 = (1 - cos (π / 12)) * (cos (π / 12) + 1 / 2) := by
  have hR := R_pos
  have hcs := sin_sq_add_cos_sq (π / 12)
  rw [div_pow, antiH_sq (by norm_num), cos12, div_eq_iff (by positivity)]
  linear_combination (-4 * (circR 12 * sin (π / 12) + 1 / 2)) * R_sin + (4 * circR 12 ^ 2) * hcs

/-- 数の部分（`ApW.band_num` に `m = 12` の囲みを入れたもの、`T ≤ 19/50`）。 -/
theorem num (u V T : ℝ) (hu : 0 ≤ u) (hV : 0 ≤ V) (hT : 0 ≤ T) (hT1 : T ≤ 19 / 50)
    (hsph : u ^ 2 + V ^ 2 + T ^ 2 = 1)
    (hVu : V * cos (π / (12 : ℕ) / 2) ≤ u * sin (π / (12 : ℕ) / 2)) :
    cos (π / (12 : ℕ) / 2) ≤ u * cos (π / (12 : ℕ) / 2) + V * sin (π / (12 : ℕ) / 2) ∨
    cos (π / (12 : ℕ) / 2) ≤ u * cos (π / (12 : ℕ) / 2) + antiH 12 / (2 * circR 12) * T := by
  obtain ⟨cl, cu⟩ := c_b
  have hp := pi_pos
  have hC0 := C_pos
  have hs0 : 0 < sin (π / (12 : ℕ) / 2) := by
    rw [e12]; exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hCs := cos_sq_add_sin_sq (π / (12 : ℕ) / 2)
  have hC2 := C_sq
  have hs2 : sin (π / (12 : ℕ) / 2) ^ 2 = 1 - (1 / 2 + cos (π / 12) / 2) := by linarith
  have hh : 0 < antiH 12 / (2 * circR 12) := div_pos H_pos (by linarith [R_pos])
  have hh2 := hp_sq
  have hq : 49950 / 1000000 ≤ (1 - cos (π / 12)) * (cos (π / 12) + 1 / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 cu) (sub_nonneg.2 cl)]
  refine ApW.band_num (a1 := 760 / 100) (a2 := 444 / 100) (b := 2254 / 10000)
    (γ := 98296 / 100000) (T0 := 1 / 10) (T1 := 19 / 50) (u0 := 98 / 100) hC0 hs0 hh hCs
    ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hu hV hT hT1 hsph hVu
  · apply ApW.sq_le_imp (mul_nonneg (by norm_num) hs0.le)
    rw [mul_pow, hs2, hC2]; linarith
  · apply ApW.sq_le_imp (mul_nonneg (by norm_num) hh.le)
    rw [mul_pow, hh2, hC2]; linarith
  · apply ApW.sq_le_imp hh.le
    rw [mul_pow, hh2, hC2]; linarith
  · rw [hC2]; linarith

/-- **幅（帯 19/50）：** 単位の向き `(x, y, S)` の `|S| ≤ 19/50` なら、頂点の組で内積の差が
`2 R cos(π/24)` 以上。 -/
theorem width (x y S : ℝ) (h1 : x ^ 2 + y ^ 2 + S ^ 2 = 1) (hS : |S| ≤ 19 / 50) :
    ∃ n k : ℕ, 2 * circR 12 * cos (π / (12 : ℕ) / 2) ≤
      x * (apVert 12 n 0 - apVert 12 k 0) + y * (apVert 12 n 1 - apVert 12 k 1)
        + S * (apVert 12 n 2 - apVert 12 k 2) :=
  ApW.ap_width (m := 12) (by norm_num) ⟨6, rfl⟩ (T1 := 19 / 50) num h1 hS

/-! ## `s*` と木の `c`、上界 -/

theorem wS_eq : 2 * circR 12 * cos (π / (12 : ℕ) / 2) = 2 * circR 12 * cos (π / 24) := by
  rw [e12]; congr 2; ring

/-- `R cos(π/24) ≤ 32133979/2²⁴`（木の `c`。`s*/2 = 1.9153244…`、右辺は `1.9153344…`）。 -/
theorem RC_le : circR 12 * cos (π / (12 : ℕ) / 2) ≤ 32133979 / 16777216 := by
  obtain ⟨l3, u3⟩ := sqrt3_b
  obtain ⟨cl, cu⟩ := c_b
  have p1 : (2 + √3) * (1 + cos (π / 12))
      ≤ (2 + 173205081 / 100000000) * (1 + 96592583 / 100000000) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  apply ApW.sq_le_imp (by norm_num)
  rw [mul_pow, R_sq, C_sq]
  nlinarith

/-- 上界：2 個は辺 `2 R cos(π/24)` の立方体に入る（軸に沿って重ねる、`Ap12Plateau.ap12_fits_le4`）。 -/
theorem ap12_fits : Fits (antiprism 12) cube 2 (2 * circR 12 * cos (π / 24)) :=
  Ap12Plateau.ap12_fits_le4 (by norm_num)

end Ap12

end

end PackLean.NS5L
