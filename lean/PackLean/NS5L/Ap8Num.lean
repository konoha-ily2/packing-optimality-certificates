import PackLean.NS5L.ApWidth
import PackLean.NS5L.ApPt0
import PackLean.NS5L.SpecApW

/-!
# NS5L：ap8（正八角反角柱）の数（2026-12-07、課題 NS5Lap）

設計 `plan/NS5L_design.md` 34 節。体は多重二次でない（`cos(π/8) = √(2 + √2)/2`）ので、定数は
`c = cos(π/8)` と `√2` の有理数の囲みで入れる（`c² = (2 + √2)/4` だけを使い、入れ子の根号は開かない）。

* `R² = (2 + √2)/2`（`R = circR 8`）、`h² = 1 − (2 + √2)(1 − c)`（`h = antiH 8`）、`ρ = R c`。
* `C² = (1 + c)/2`（`C = cos(π/16)`）、`(h/2R)² = (1 − c)(c + 1/2)`。
* 表 `ap8_tab`（`10⁶` 倍、`ApPt0.apPtOk0` 用）と、帯の数の部分 `num`（`T ≤ 14/25`）、幅 `width`、
  上界 `ap8_fits`、木の `c` との関係 `RC_le`（`R C ≤ 21499295/2²⁴`、差 1.2×10⁻⁷ なので囲みは 9 桁）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open scoped Pointwise

noncomputable section

namespace Ap8

theorem e8 : ((8 : ℕ) : ℝ) = 8 := by norm_num

theorem sq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- `√2` の 9 桁の囲み。 -/
theorem sqrt2_b : 141421356 / 100000000 ≤ √2 ∧ √2 ≤ 141421357 / 100000000 := by
  have h2 := sq2
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- `c = cos(π/8)`：`c² = (2 + √2)/4`。 -/
theorem c_sq : cos (π / 8) ^ 2 = (2 + √2) / 4 := by
  rw [Real.cos_sq, show 2 * (π / 8) = π / 4 by ring, cos_pi_div_four]
  ring

theorem c_pos : 0 < cos (π / 8) := by
  have hp := pi_pos
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem s_pos : 0 < sin (π / 8) := by
  have hp := pi_pos
  exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)

theorem s_sq : sin (π / 8) ^ 2 = (2 - √2) / 4 := by
  have := sin_sq_add_cos_sq (π / 8)
  rw [c_sq] at this
  linarith

/-- `c` の 8 桁の囲み。 -/
theorem c_b : 92387953 / 100000000 ≤ cos (π / 8) ∧ cos (π / 8) ≤ 92387954 / 100000000 := by
  obtain ⟨l2, u2⟩ := sqrt2_b
  have hp := c_pos
  have h := c_sq
  constructor
  · apply ApW.sq_le_imp hp.le
    rw [h]; nlinarith
  · apply ApW.sq_le_imp (by norm_num)
    rw [h]; nlinarith

/-- `sin(π/8)` の 6 桁の囲み。 -/
theorem s_b : 382683 / 1000000 ≤ sin (π / 8) ∧ sin (π / 8) ≤ 382684 / 1000000 := by
  obtain ⟨l2, u2⟩ := sqrt2_b
  have hp := s_pos
  have h := s_sq
  constructor
  · apply ApW.sq_le_imp hp.le
    rw [h]; nlinarith
  · apply ApW.sq_le_imp (by norm_num)
    rw [h]; nlinarith

theorem cos8 : cos (π / (8 : ℕ)) = cos (π / 8) := by rw [e8]
theorem sin8 : sin (π / (8 : ℕ)) = sin (π / 8) := by rw [e8]

theorem R_pos : 0 < circR 8 := ApW.circR_pos (by norm_num)

theorem R_sin : circR 8 * sin (π / 8) = 1 / 2 := by
  have := circR_sin (m := 8) (by norm_num)
  rwa [sin8] at this

/-- `R² = (2 + √2)/2`。 -/
theorem R_sq : circR 8 ^ 2 = (2 + √2) / 2 := by
  have h : (circR 8 * sin (π / 8)) ^ 2 = (1 / 2) ^ 2 := by rw [R_sin]
  rw [mul_pow, s_sq] at h
  have hR2 : circR 8 ^ 2 * (2 - √2) = 1 := by linarith
  linear_combination ((2 + √2) / 2) * hR2 + (circR 8 ^ 2 / 2) * sq2

theorem R_b : 1306562 / 1000000 ≤ circR 8 ∧ circR 8 ≤ 1306564 / 1000000 := by
  obtain ⟨l2, u2⟩ := sqrt2_b
  have hp := R_pos
  have h := R_sq
  constructor
  · apply ApW.sq_le_imp hp.le
    rw [h]; nlinarith
  · apply ApW.sq_le_imp (by norm_num)
    rw [h]; nlinarith

theorem inr8 : inr 8 = circR 8 * cos (π / 8) := by
  rw [← circR_mul_cos (m := 8) (by norm_num), cos8]

theorem H_pos : 0 < antiH 8 := antiH_pos (by norm_num)

/-- `h² = 1 − (2 + √2)(1 − c)`。 -/
theorem H_sq : antiH 8 ^ 2 = 1 - (2 + √2) * (1 - cos (π / 8)) := by
  rw [antiH_sq (by norm_num), R_sq, cos8]
  ring

theorem H_b : 860294 / 1000000 ≤ antiH 8 ∧ antiH 8 ≤ 860297 / 1000000 := by
  obtain ⟨l2, u2⟩ := sqrt2_b
  obtain ⟨cl, cu⟩ := c_b
  have hp := H_pos
  have h := H_sq
  have p1 : (2 + √2) * (1 - cos (π / 8))
      ≤ (2 + 141421357 / 100000000) * (1 - 92387953 / 100000000) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have p2 : (2 + 141421356 / 100000000) * (1 - 92387954 / 100000000)
      ≤ (2 + √2) * (1 - cos (π / 8)) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  constructor
  · apply ApW.sq_le_imp hp.le
    rw [h]; nlinarith
  · apply ApW.sq_le_imp (by norm_num)
    rw [h]; nlinarith

/-! ## 表（`10⁶` 倍） -/

/-- `10⁶ cos(jπ/8)`・`10⁶ sin(jπ/8)` の囲み（`j = 0, …, 15`）。 -/
def cs8 : List (Iv × Iv) :=
  [(⟨1000000, 1000000⟩, ⟨0, 0⟩), (⟨923879, 923880⟩, ⟨382683, 382684⟩),
   (⟨707106, 707107⟩, ⟨707106, 707107⟩), (⟨382683, 382684⟩, ⟨923879, 923880⟩),
   (⟨0, 0⟩, ⟨1000000, 1000000⟩), (⟨-382684, -382683⟩, ⟨923879, 923880⟩),
   (⟨-707107, -707106⟩, ⟨707106, 707107⟩), (⟨-923880, -923879⟩, ⟨382683, 382684⟩),
   (⟨-1000000, -1000000⟩, ⟨0, 0⟩), (⟨-923880, -923879⟩, ⟨-382684, -382683⟩),
   (⟨-707107, -707106⟩, ⟨-707107, -707106⟩), (⟨-382684, -382683⟩, ⟨-923880, -923879⟩),
   (⟨0, 0⟩, ⟨-1000000, -1000000⟩), (⟨382683, 382684⟩, ⟨-923880, -923879⟩),
   (⟨707106, 707107⟩, ⟨-707107, -707106⟩), (⟨923879, 923880⟩, ⟨-382684, -382683⟩)]

local macro "ap8fin" : tactic =>
  `(tactic| (simp only [cs8, List.getD_cons_zero, List.getD_cons_succ, IvMem]; push_cast;
             refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith))

theorem ap8_cs : ∀ j : ℕ, j < 2 * 8 →
    IvMem (((1000000 : ℤ) : ℝ) * cos (π * (j : ℝ) / (8 : ℕ))) (cs8.getD j ivZ2).1 ∧
    IvMem (((1000000 : ℤ) : ℝ) * sin (π * (j : ℝ) / (8 : ℕ))) (cs8.getD j ivZ2).2 := by
  intro j hj
  obtain ⟨cl, cu⟩ := c_b
  obtain ⟨sl, su⟩ := s_b
  obtain ⟨l2, u2⟩ := sqrt2_b
  have c4 := cos_pi_div_four
  have s4 := sin_pi_div_four
  interval_cases j
  · rw [show π * ((0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 0 by push_cast; ring, cos_zero, sin_zero]
    ap8fin
  · rw [show π * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 8 by push_cast; ring]
    ap8fin
  · rw [show π * ((2 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 4 by push_cast; ring, c4, s4]
    ap8fin
  · rw [show π * ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 2 - π / 8 by push_cast; ring,
      cos_pi_div_two_sub, sin_pi_div_two_sub]
    ap8fin
  · rw [show π * ((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 2 by push_cast; ring, cos_pi_div_two,
      sin_pi_div_two]
    ap8fin
  · rw [show π * ((5 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 8 + π / 2 by push_cast; ring,
      cos_add_pi_div_two, sin_add_pi_div_two]
    ap8fin
  · rw [show π * ((6 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 4 + π / 2 by push_cast; ring,
      cos_add_pi_div_two, sin_add_pi_div_two, c4, s4]
    ap8fin
  · rw [show π * ((7 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π - π / 8 by push_cast; ring, cos_pi_sub,
      sin_pi_sub]
    ap8fin
  · rw [show π * ((8 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π by push_cast; ring, cos_pi, sin_pi]
    ap8fin
  · rw [show π * ((9 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 8 + π by push_cast; ring, cos_add_pi,
      sin_add_pi]
    ap8fin
  · rw [show π * ((10 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 4 + π by push_cast; ring, cos_add_pi,
      sin_add_pi, c4, s4]
    ap8fin
  · rw [show π * ((11 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = (π / 2 - π / 8) + π by push_cast; ring,
      cos_add_pi, sin_add_pi, cos_pi_div_two_sub, sin_pi_div_two_sub]
    ap8fin
  · rw [show π * ((12 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = π / 2 + π by push_cast; ring, cos_add_pi,
      sin_add_pi, cos_pi_div_two, sin_pi_div_two]
    ap8fin
  · rw [show π * ((13 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = (π / 8 + π / 2) + π by push_cast; ring,
      cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two]
    ap8fin
  · rw [show π * ((14 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = (π / 4 + π / 2) + π by push_cast; ring,
      cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two, c4, s4]
    ap8fin
  · rw [show π * ((15 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) = 2 * π - π / 8 by push_cast; ring,
      cos_two_pi_sub, sin_two_pi_sub]
    ap8fin

/-- 表（`10⁶` 倍）の挟み込み。 -/
theorem ap8_tab : ApTab0 8 1000000 ⟨860294, 860297⟩ ⟨99455, 99459⟩ 1081246 cs8 := by
  obtain ⟨cl, cu⟩ := c_b
  obtain ⟨rl, ru⟩ := R_b
  obtain ⟨hl, hu⟩ := H_b
  have hR := R_pos
  have hH := H_pos
  -- `R (1 − c)` と `R (1 + c)` の囲み
  have q1 : 1306562 / 1000000 * (1 - 92387954 / 100000000) ≤ circR 8 * (1 - cos (π / 8)) :=
    mul_le_mul rl (by linarith) (by norm_num) hR.le
  have q2 : circR 8 * (1 - cos (π / 8)) ≤ 1306564 / 1000000 * (1 - 92387953 / 100000000) :=
    mul_le_mul ru (by linarith) (by linarith) (by norm_num)
  have q3 : 1306562 / 1000000 * (1 + 92387953 / 100000000) ≤ circR 8 * (1 + cos (π / 8)) :=
    mul_le_mul rl (by linarith) (by norm_num) hR.le
  refine ⟨?_, ?_, ?_, ap8_cs⟩
  · change ((860294 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * antiH 8 ∧
      ((1000000 : ℤ) : ℝ) * antiH 8 ≤ ((860297 : ℤ) : ℝ)
    push_cast
    constructor <;> linarith
  · change ((99455 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * (circR 8 - inr 8) ∧
      ((1000000 : ℤ) : ℝ) * (circR 8 - inr 8) ≤ ((99459 : ℤ) : ℝ)
    rw [inr8]
    push_cast
    constructor <;> linarith
  · change ((1081246 : ℤ) : ℝ) ≤ ((1000000 : ℤ) : ℝ) * apB 8
    rw [apB, inr8]
    push_cast
    have q4 : 860294 / 1000000 * (1306562 / 1000000 * (1 + 92387953 / 100000000))
        ≤ antiH 8 * (circR 8 * (1 + cos (π / 8))) :=
      mul_le_mul hl q3 (by norm_num) hH.le
    linarith

/-! ## 帯の数の部分 -/

theorem C_pos : 0 < cos (π / (8 : ℕ) / 2) := by
  have hp := pi_pos
  rw [e8]
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- `cos²(π/16) = (1 + c)/2`。 -/
theorem C_sq : cos (π / (8 : ℕ) / 2) ^ 2 = 1 / 2 + cos (π / 8) / 2 := by
  rw [Real.cos_sq, show 2 * (π / (8 : ℕ) / 2) = π / 8 by rw [e8]; ring]

/-- `(h/2R)² = (1 − c)(c + 1/2)`。 -/
theorem hp_sq : (antiH 8 / (2 * circR 8)) ^ 2 = (1 - cos (π / 8)) * (cos (π / 8) + 1 / 2) := by
  have hR := R_pos
  have hcs := sin_sq_add_cos_sq (π / 8)
  rw [div_pow, antiH_sq (by norm_num), cos8, div_eq_iff (by positivity)]
  linear_combination (-4 * (circR 8 * sin (π / 8) + 1 / 2)) * R_sin + (4 * circR 8 ^ 2) * hcs

/-- 数の部分（`ApW.band_num` に `m = 8` の囲みを入れたもの、`T ≤ 14/25`）。 -/
theorem num (u V T : ℝ) (hu : 0 ≤ u) (hV : 0 ≤ V) (hT : 0 ≤ T) (hT1 : T ≤ 14 / 25)
    (hsph : u ^ 2 + V ^ 2 + T ^ 2 = 1)
    (hVu : V * cos (π / (8 : ℕ) / 2) ≤ u * sin (π / (8 : ℕ) / 2)) :
    cos (π / (8 : ℕ) / 2) ≤ u * cos (π / (8 : ℕ) / 2) + V * sin (π / (8 : ℕ) / 2) ∨
    cos (π / (8 : ℕ) / 2) ≤ u * cos (π / (8 : ℕ) / 2) + antiH 8 / (2 * circR 8) * T := by
  obtain ⟨cl, cu⟩ := c_b
  have hp := pi_pos
  have hC0 := C_pos
  have hs0 : 0 < sin (π / (8 : ℕ) / 2) := by
    rw [e8]; exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hCs := cos_sq_add_sin_sq (π / (8 : ℕ) / 2)
  have hC2 := C_sq
  have hs2 : sin (π / (8 : ℕ) / 2) ^ 2 = 1 - (1 / 2 + cos (π / 8) / 2) := by linarith
  have hh : 0 < antiH 8 / (2 * circR 8) := div_pos H_pos (by linarith [R_pos])
  have hh2 := hp_sq
  have hq : 108384 / 1000000 ≤ (1 - cos (π / 8)) * (cos (π / 8) + 1 / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 cu) (sub_nonneg.2 cl)]
  refine ApW.band_num (a1 := 503 / 100) (a2 := 298 / 100) (b := 3356 / 10000)
    (γ := 96193 / 100000) (T0 := 1 / 5) (T1 := 14 / 25) (u0 := 945 / 1000) hC0 hs0 hh hCs
    ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hu hV hT hT1 hsph hVu
  · apply ApW.sq_le_imp (mul_nonneg (by norm_num) hs0.le)
    rw [mul_pow, hs2, hC2]; linarith
  · apply ApW.sq_le_imp (mul_nonneg (by norm_num) hh.le)
    rw [mul_pow, hh2, hC2]; linarith
  · apply ApW.sq_le_imp hh.le
    rw [mul_pow, hh2, hC2]; linarith
  · rw [hC2]; linarith

/-- **幅：** 単位の向き `(x, y, S)` の `|S| ≤ 14/25` なら、頂点の組で内積の差が `2 R cos(π/16)` 以上。 -/
theorem width (x y S : ℝ) (h1 : x ^ 2 + y ^ 2 + S ^ 2 = 1) (hS : |S| ≤ 14 / 25) :
    ∃ n k : ℕ, 2 * circR 8 * cos (π / (8 : ℕ) / 2) ≤
      x * (apVert 8 n 0 - apVert 8 k 0) + y * (apVert 8 n 1 - apVert 8 k 1)
        + S * (apVert 8 n 2 - apVert 8 k 2) :=
  ApW.ap_width (m := 8) (by norm_num) ⟨4, rfl⟩ (T1 := 14 / 25) num h1 hS

/-! ## `s*` と木の `c`、上界 -/

theorem wS_eq : 2 * circR 8 * cos (π / (8 : ℕ) / 2) = 2 * circR 8 * cos (π / 16) := by
  rw [e8]; congr 2; ring

/-- `R cos(π/16) ≤ 21499295/2²⁴`（木の `c`。`s*/2 = 1.28145772…`、右辺は `1.28145784…`）。 -/
theorem RC_le : circR 8 * cos (π / (8 : ℕ) / 2) ≤ 21499295 / 16777216 := by
  obtain ⟨l2, u2⟩ := sqrt2_b
  obtain ⟨cl, cu⟩ := c_b
  have p1 : (2 + √2) * (1 + cos (π / 8))
      ≤ (2 + 141421357 / 100000000) * (1 + 92387954 / 100000000) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  apply ApW.sq_le_imp (by norm_num)
  rw [mul_pow, R_sq, C_sq]
  nlinarith

theorem ap8_fits : Fits (antiprism 8) cube 2 (2 * circR 8 * cos (π / 16)) := by
  obtain ⟨cl, cu⟩ := c_b
  obtain ⟨rl, ru⟩ := R_b
  obtain ⟨hl, hu⟩ := H_b
  have hC0 := C_pos
  rw [← wS_eq]
  refine ApW.antiprism_fits_two_twist (m := 8) (j := 4) (by norm_num) rfl ?_
  have hC : 97 / 100 ≤ cos (π / (8 : ℕ) / 2) := by
    apply ApW.sq_le_imp hC0.le
    rw [C_sq]; linarith
  have := mul_le_mul rl hC (by norm_num) R_pos.le
  linarith

end Ap8

end

end PackLean.NS5L
