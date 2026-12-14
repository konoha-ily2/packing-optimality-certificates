import PackLean.NS5L.ApWidth
import PackLean.NS5L.SpecApW

/-!
# NS5L：ap6incub_n02（正六角反角柱・辺 1 を 2 個、立方体の容器の辺の最小値は `(√2 + √6)/2`、2026-12-07）

設計 `plan/NS5L_design.md` 34 節。箱の木は使わない。

* 下界 `ap6_no_place`：辺 `s < (√2 + √6)/2` の立方体には駒が **1 個も** 入らない（`ApW.ap_width` の帯が
  `|S| ≤ 3/5` まで言え、`1/√3 < 3/5` なので、駒の軸の成分が最小の軸で幅が足りない）。
* 上界 `ap6_fits`：軸のまわりに `π/12` 回した 2 個を重ねる（`ApW.antiprism_fits_two_twist`）。

数は `circR 6 = 1`・`cos(π/6) = √3/2`・`cos²(π/12) = (2 + √3)/4`・`h² = √3 − 1` と、`√3` の 4 桁の囲みだけ。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open scoped Pointwise

noncomputable section

namespace Ap6

theorem e6 : ((6 : ℕ) : ℝ) = 6 := by norm_num

theorem sqrt3_bounds : 1732 / 1000 ≤ √3 ∧ √3 ≤ 17321 / 10000 := by
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

theorem circR6 : circR 6 = 1 := by
  unfold circR
  rw [e6, sin_pi_div_six]
  norm_num

theorem cos6 : cos (π / (6 : ℕ)) = √3 / 2 := by rw [e6, cos_pi_div_six]

theorem antiH6_sq : antiH 6 ^ 2 = √3 - 1 := by
  rw [antiH_sq (by norm_num), circR6, cos6]
  ring

/-- `cos²(π/12) = (2 + √3)/4`。 -/
theorem C_sq : cos (π / (6 : ℕ) / 2) ^ 2 = (2 + √3) / 4 := by
  rw [Real.cos_sq, show 2 * (π / (6 : ℕ) / 2) = π / (6 : ℕ) by ring, cos6]
  ring

theorem C_pos : 0 < cos (π / (6 : ℕ) / 2) := by
  have hp := pi_pos
  rw [e6]
  exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- 数の部分（`ApW.band_num` に `m = 6` の囲みを入れたもの、`T ≤ 3/5`）。 -/
theorem num (u V T : ℝ) (hu : 0 ≤ u) (hV : 0 ≤ V) (hT : 0 ≤ T) (hT1 : T ≤ 3 / 5)
    (hsph : u ^ 2 + V ^ 2 + T ^ 2 = 1)
    (hVu : V * cos (π / (6 : ℕ) / 2) ≤ u * sin (π / (6 : ℕ) / 2)) :
    cos (π / (6 : ℕ) / 2) ≤ u * cos (π / (6 : ℕ) / 2) + V * sin (π / (6 : ℕ) / 2) ∨
    cos (π / (6 : ℕ) / 2) ≤ u * cos (π / (6 : ℕ) / 2) + antiH 6 / (2 * circR 6) * T := by
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  have hp := pi_pos
  have hC0 := C_pos
  have hs0 : 0 < sin (π / (6 : ℕ) / 2) := by
    rw [e6]; exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hCs := cos_sq_add_sin_sq (π / (6 : ℕ) / 2)
  have hC2 := C_sq
  have hs2 : sin (π / (6 : ℕ) / 2) ^ 2 = 1 - (2 + √3) / 4 := by linarith
  have hH := antiH_pos (m := 6) (by norm_num)
  have hh : 0 < antiH 6 / (2 * circR 6) := by rw [circR6]; positivity
  have hh2 : (antiH 6 / (2 * circR 6)) ^ 2 = (√3 - 1) / 4 := by
    rw [circR6, div_pow, antiH6_sq]; norm_num
  refine ApW.band_num (a1 := 374 / 100) (a2 := 227 / 100) (b := 442 / 1000) (γ := 9329 / 10000)
    (T0 := 1 / 5) (T1 := 3 / 5) (u0 := 94 / 100) hC0 hs0 hh hCs ?_ ?_ ?_ ?_ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hV hT hT1 hsph hVu
  · apply ApW.sq_le_imp (by positivity)
    rw [mul_pow, hs2, hC2]; linarith
  · apply ApW.sq_le_imp (by positivity)
    rw [mul_pow, hh2, hC2]; linarith
  · apply ApW.sq_le_imp hh.le
    rw [mul_pow, hh2, hC2]; linarith
  · rw [hC2]; linarith

/-- **幅：** 単位の向き `(x, y, S)` の `S² ≤ 1/3` なら、頂点の組で内積の差が `2 R cos(π/12)` 以上。 -/
theorem width (x y S : ℝ) (h1 : x ^ 2 + y ^ 2 + S ^ 2 = 1) (hS : S ^ 2 ≤ 1 / 3) :
    ∃ n k : ℕ, 2 * circR 6 * cos (π / (6 : ℕ) / 2) ≤
      x * (apVert 6 n 0 - apVert 6 k 0) + y * (apVert 6 n 1 - apVert 6 k 1)
        + S * (apVert 6 n 2 - apVert 6 k 2) :=
  ApW.ap_width (m := 6) (by norm_num) ⟨3, rfl⟩ (T1 := 3 / 5) num h1 (by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (S - 3 / 5), sq_nonneg (S + 3 / 5)])

/-- `2 R cos(π/12) = (√2 + √6)/2`。 -/
theorem wS_eq : 2 * circR 6 * cos (π / (6 : ℕ) / 2) = (√2 + √6) / 2 := by
  have hC0 := C_pos
  have h6 : √6 = √2 * √3 := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num) 3]; norm_num
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : cos (π / (6 : ℕ) / 2) = (√2 + √6) / 4 := by
    have hb : 0 ≤ (√2 + √6) / 4 := by positivity
    have hsq : cos (π / (6 : ℕ) / 2) ^ 2 = ((√2 + √6) / 4) ^ 2 := by
      rw [C_sq, h6]
      linear_combination (-(1 + 2 * √3 + √3 ^ 2) / 16) * h2 + (-1 / 8 : ℝ) * h3
    exact le_antisymm (ApW.sq_le_imp hb hsq.le) (ApW.sq_le_imp hC0.le hsq.ge)
  rw [circR6, e]
  ring

/-- **下界（駒 1 個）：** 辺 `s < (√2 + √6)/2` の立方体に、正六角反角柱はどう置いても入らない。 -/
theorem ap6_no_place {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (√2 + √6) / 2) (g : Motion) :
    ¬ g '' antiprism 6 ⊆ s • cube :=
  ApW.ap_no_place_of_width (m := 6) (by norm_num) (w := 2 * circR 6 * cos (π / (6 : ℕ) / 2))
    width hs0 (by rw [wS_eq]; exact hs) g

/-- 下界：2 個は入らない（鏡映込み）。 -/
theorem ap6_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (√2 + √6) / 2) :
    ¬ FitsRefl (antiprism 6) cube 2 s := by
  rintro ⟨g, -, hin, -⟩
  exact ap6_no_place hs0 hs (g 0) (hin 0)

/-- 上界：軸のまわりに `π/12` 回した 2 個を重ねる。 -/
theorem ap6_fits : Fits (antiprism 6) cube 2 ((√2 + √6) / 2) := by
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  have hC0 := C_pos
  rw [← wS_eq]
  refine ApW.antiprism_fits_two_twist (m := 6) (j := 3) (by norm_num) rfl ?_
  apply ApW.sq_le_imp (by rw [circR6]; linarith)
  rw [circR6, one_mul, antiH6_sq, C_sq]
  linarith

end Ap6

/-- **ap6incub_n02**：`IsMinEdge (antiprism 6) cube 2 ((√2 + √6)/2)`。 -/
theorem ap6incub_n02_holds : ap6incub_n02 := by
  refine ⟨⟨by positivity, Ap6.ap6_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact Ap6.ap6_not_fits hs0 (lt_of_not_ge h) hfit.fitsRefl

end

end PackLean.NS5L
