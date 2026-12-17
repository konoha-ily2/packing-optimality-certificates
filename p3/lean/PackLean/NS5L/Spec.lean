import Mathlib
import PackLean.Formal.Spec

/-!
# NS5L 段 1：正角柱・反角柱を立方体の容器に 2 個（主張の形だけ、2026-12-02）

ここは **主張を書くだけ** の所。`… : Prop` は証明ではない（証明は後の段）。定理は定義の確かめだけ。

* 駒は H の形（半空間の交わり）で書く。本家（platonic-packing の lean-optimality）の `pprism` と式の形を
  合わせたが、コードは写していない。
* 角柱 `prism m L`：底は辺 1 の正 `m` 角形（内接円の半径 `inr m = 1/(2 tan(π/m))`、外接円の半径
  `circR m = 1/(2 sin(π/m))`）、高さ `L`、中心が原点、軸は `z`。側面 `k` の外向きの単位法線は
  `(cos(2πk/m), sin(2πk/m), 0)`。頂点は角度 `(2j+1)π/m`、半径 `circR m`、高さ `±L/2`（`prism_vertex_mem`）。
* 反角柱 `antiprism m`：辺 1。上の `m` 角形の頂点は角度 `2πk/m`・高さ `+h/2`、下は角度 `(2k+1)π/m`・
  高さ `−h/2`、`h = antiH m = √(1 − 2R²(1 − cos(π/m)))`（`R = circR m`）。面は上下の 2 枚と三角形 `2m` 枚：
  三角形 `j` は方位 `jπ/m` の縦の面の中にある法線 `(h cos, h sin, ±(R − ρ))` を持ち、
  `j` が奇数なら上の辺の三角形（`+`）、偶数なら下の辺の三角形（`−`）。高さは `h (R + ρ)/2`。
* 容器は `Formal.cube`（辺 1、中心が原点）。主張の形は `Formal.IsMinEdge`（回転＋並進だけ）。

設計：`plan/NS5L_design.md` 1 節。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

/-- 辺 1 の正 `m` 角形の内接円の半径 `1/(2 tan(π/m))`。 -/
def inr (m : ℕ) : ℝ := 1 / (2 * tan (π / m))

/-- 辺 1 の正 `m` 角形の外接円の半径 `1/(2 sin(π/m))`。 -/
def circR (m : ℕ) : ℝ := 1 / (2 * sin (π / m))

/-- 正 `m` 角柱（底の辺 1、高さ `L`、中心が原点、軸は `z`）。側面 `k` の外向きの法線は
`(cos(2πk/m), sin(2πk/m), 0)`、その高さは `inr m`。上下の面は `|y₂| ≤ L/2`。 -/
def prism (m : ℕ) (L : ℝ) : Set E3 :=
  {y | (∀ k : Fin m, cos (2 * π * (k : ℕ) / m) * y 0 + sin (2 * π * (k : ℕ) / m) * y 1 ≤ inr m) ∧
       |y 2| ≤ L / 2}

/-- 辺 1 の正 `m` 反角柱の高さ `√(1 − 2R²(1 − cos(π/m)))`（`R = circR m`）。 -/
def antiH (m : ℕ) : ℝ := √(1 - 2 * circR m ^ 2 * (1 - cos (π / m)))

/-- 正 `m` 反角柱（辺 1、中心が原点、軸は `z`）。上下の面 `|y₂| ≤ h/2` と、三角形 `j : Fin (2m)`：
`h (cos(jπ/m) y₀ + sin(jπ/m) y₁) + (−1)^(j+1) (R − ρ) y₂ ≤ h (R + ρ)/2`。 -/
def antiprism (m : ℕ) : Set E3 :=
  {y | |y 2| ≤ antiH m / 2 ∧
       ∀ j : Fin (2 * m),
         antiH m * (cos (π * (j : ℕ) / m) * y 0 + sin (π * (j : ℕ) / m) * y 1)
           + (-1) ^ ((j : ℕ) + 1) * (circR m - inr m) * y 2
           ≤ antiH m * (circR m + inr m) / 2}

/-! ## 主張（証明ではない）

型 M（`s* = 2L`、2 個を軸に沿って重ねる）の 5 件。名前は `data/records` の `pr{m}l{L}incub`
（`l15` は `L = 3/2`）。 -/

/-- 正五角柱（高さ 1）2 個の立方体の容器の最小の辺は 2。 -/
def pr5incub_n02 : Prop := IsMinEdge (prism 5 1) cube 2 2

/-- 正八角柱（高さ 3/2）2 個：3。 -/
def pr8l15incub_n02 : Prop := IsMinEdge (prism 8 (3 / 2)) cube 2 3

/-- 正八角柱（高さ 2）2 個：4。 -/
def pr8l2incub_n02 : Prop := IsMinEdge (prism 8 2) cube 2 4

/-- 正十二角柱（高さ 3）2 個：6。 -/
def pr12l3incub_n02 : Prop := IsMinEdge (prism 12 3) cube 2 6

/-- 正六角柱（高さ 3/2）2 個：3（ふたの補題 `cap_ineq` の外、`plan/NS5L_design.md` 4 節）。 -/
def pr6l15incub_n02 : Prop := IsMinEdge (prism 6 (3 / 2)) cube 2 3

/-! ## 定義の確かめ（主張ではない） -/

theorem pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < π / m := by
  have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  positivity

theorem pi_div_le {m : ℕ} (hm : 3 ≤ m) : π / m ≤ π / 3 := by
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) this

theorem sin_pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < sin (π / m) :=
  sin_pos_of_pos_of_lt_pi (pi_div_pos hm) (by linarith [pi_div_le hm, pi_pos])

theorem cos_pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < cos (π / m) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_div_pos hm, pi_pos], by linarith [pi_div_le hm, pi_pos]⟩

/-- `R cos(π/m) = ρ`（外接円の半径と内接円の半径）。 -/
theorem circR_mul_cos {m : ℕ} (hm : 3 ≤ m) : circR m * cos (π / m) = inr m := by
  have hs := (sin_pi_div_pos hm).ne'
  have hc := (cos_pi_div_pos hm).ne'
  rw [circR, inr, tan_eq_sin_div_cos]
  field_simp

theorem inr_pos {m : ℕ} (hm : 3 ≤ m) : 0 < inr m := by
  rw [← circR_mul_cos hm, circR]
  have := sin_pi_div_pos hm
  have := cos_pi_div_pos hm
  positivity

/-- 隣り合う 2 頂点（角度の差 `2π/m`、半径 `R`）の距離の 2 乗は 1（底の辺が 1）。 -/
theorem circR_chord {m : ℕ} (hm : 3 ≤ m) :
    2 * circR m ^ 2 * (1 - cos (2 * (π / m))) = 1 := by
  have hs := (sin_pi_div_pos hm).ne'
  rw [cos_two_mul, circR, cos_sq']
  field_simp
  ring

/-- 中心は角柱に入る。 -/
theorem zero_mem_prism {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 ≤ L) : (0 : E3) ∈ prism m L := by
  refine ⟨fun k => ?_, ?_⟩
  · simp only [PiLp.zero_apply, mul_zero, add_zero]
    exact (inr_pos hm).le
  · simp only [PiLp.zero_apply, abs_zero]
    linarith

/-- `cos((2n+1)π/m) ≤ cos(π/m)`（`n` は整数）：角度 `(2j+1)π/m` の頂点は、どの側面の内側にもある。 -/
theorem cos_odd_le {m : ℕ} (hm : 3 ≤ m) (n : ℤ) :
    cos ((2 * n + 1) * (π / m)) ≤ cos (π / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set a := π / m with ha
  have ha0 : 0 < a := pi_div_pos hm
  have hma : (m : ℝ) * a = π := by rw [ha]; field_simp
  -- n を m を法として 0 ≤ r < m に減らす：(2n+1)a = (2r+1)a + 2π q
  set q := n / m
  set r := n % m
  have hn : n = r + m * q := by have := Int.emod_add_mul_ediv n m; linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by exact_mod_cast (by omega : m ≠ 0))
  have hrm : r < m := Int.emod_lt_of_pos n (by exact_mod_cast (by omega : 0 < m))
  have hcos : cos ((2 * n + 1) * a) = cos ((2 * r + 1) * a) := by
    have : (2 * (n : ℝ) + 1) * a = (2 * r + 1) * a + (q : ℤ) * (2 * π) := by
      rw [hn]; push_cast; rw [← hma]; ring
    rw [this, cos_add_int_mul_two_pi]
  rw [hcos]
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrm' : (r : ℝ) + 1 ≤ m := by exact_mod_cast (show r + 1 ≤ (m : ℤ) by omega)
  set x := (2 * (r : ℝ) + 1) * a
  have hx1 : a ≤ x := by nlinarith
  have hx2 : x ≤ 2 * π - a := by nlinarith
  rcases le_total x π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi ha0.le h hx1
  · have : cos x = cos (2 * π - x) := by rw [cos_two_pi_sub]
    rw [this]
    exact cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) (by linarith)

/-- 角柱の頂点（座標が `(R cos((2j+1)π/m), R sin((2j+1)π/m), ±L/2)` の点）は角柱に入る。 -/
theorem prism_vertex_mem {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (j : ℕ) (y : E3)
    (h0 : y 0 = circR m * cos ((2 * j + 1) * (π / m)))
    (h1 : y 1 = circR m * sin ((2 * j + 1) * (π / m))) (h2 : |y 2| = L / 2) :
    y ∈ prism m L := by
  have hR : 0 ≤ circR m := by
    have := sin_pi_div_pos hm; rw [circR]; positivity
  refine ⟨fun k => ?_, h2.le⟩
  set A : ℝ := 2 * π * (k : ℕ) / m
  set B : ℝ := (2 * j + 1) * (π / m)
  have h := cos_odd_le hm ((j : ℤ) - ((k : ℕ) : ℤ))
  have hang : (2 * (((j : ℤ) - ((k : ℕ) : ℤ) : ℤ) : ℝ) + 1) * (π / m) = B - A := by
    simp only [A, B]; push_cast; ring
  rw [hang, cos_sub] at h
  rw [h0, h1, ← circR_mul_cos hm]
  have : cos A * (circR m * cos B) + sin A * (circR m * sin B)
      = circR m * (cos B * cos A + sin B * sin A) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h hR

end

end PackLean.NS5L
