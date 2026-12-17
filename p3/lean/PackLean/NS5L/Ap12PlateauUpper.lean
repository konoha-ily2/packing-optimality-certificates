import PackLean.NS5L.HullEq
import PackLean.NS5L.StackUpper

/-!
# NS5L 段 6：台地 ap12incub_n03・n04 の上界（正十二反角柱を軸に沿って重ねる、2026-12-06、NS5Lpu）

設計 `plan/NS5L_design.md` 27.5 の 2、配置は `pp/newsolids/opt2/README.md` 5.10
（`plateau_upper.py` の `ap12`）。

* 辺 `S = 2 R cos(π/24)`（`R = circR 12`）。回し `A12`：新しい `x` は駒の軸 `z`、新しい `y`・`z` は
  水平面を `φ = π/24` だけ回したもの（`u = (cos φ, sin φ, 0) → e_y`）。
* 頂点 `apVert 12 n`（角度 `nπ/12`、半径 `R`）の新しい `y`・`z` は `R cos((2n−1)φ)`・`R cos((2n−13)φ)`
  （加法定理）。`φ` の奇数倍の `cos` は絶対値が `cos φ` 以下（`abs_cos_odd`、`48φ = 2π` で余りをとり、
  `cos` の `[0, π]` での単調）。凸包（`antiprism_eq_convexHull`）で駒全体へ。
* 新しい `x` は `|y₂| ≤ h/2`（`h = antiH 12`）に並進 `tᵢ = −S/2 + h/2 + i h`。`n h ≤ S`（`n ≤ 4`、
  `h ≤ 0.8661`・`S ≥ 3.77`）なら壁の内側、隣どうしは平面 `x = −S/2 + (i+1) h` で分かれる。

Lean の数は `Real.cos (π / 24)` のまま（入れ子の根号にしない）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Pointwise Matrix

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

namespace Ap12Plateau

/-- `φ = π/24`。 -/
def φ : ℝ := π / 24

theorem φ_pos : 0 < φ := by unfold φ; positivity

/-- **`φ` の奇数倍の `cos` は `cos φ` 以下。** -/
theorem cos_odd_le (k : ℤ) (hk : Odd k) : cos (k * φ) ≤ cos φ := by
  obtain ⟨m, rfl⟩ := hk
  set r := (2 * m + 1) % 48 with hr
  set q := (2 * m + 1) / 48 with hq
  have hsplit : 2 * m + 1 = r + 48 * q := by omega
  have r1 : 1 ≤ r := by omega
  have r47 : r ≤ 47 := by omega
  have e : (((2 * m + 1 : ℤ)) : ℝ) * φ = (r : ℝ) * φ + q * (2 * π) := by
    rw [hsplit]; push_cast; unfold φ; ring
  rw [e, cos_add_int_mul_two_pi]
  have hp := pi_pos
  have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have r47' : (r : ℝ) ≤ 47 := by exact_mod_cast r47
  unfold φ
  rcases le_total r 24 with h | h
  · have h' : (r : ℝ) ≤ 24 := by exact_mod_cast h
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  · have h' : (24 : ℝ) ≤ r := by exact_mod_cast h
    rw [← cos_two_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- **`φ` の奇数倍の `cos` の絶対値は `cos φ` 以下。** -/
theorem abs_cos_odd (k : ℤ) (hk : Odd k) : |cos (k * φ)| ≤ cos φ := by
  rw [abs_le]
  refine ⟨?_, cos_odd_le k hk⟩
  have h := cos_odd_le (k - 24) (by obtain ⟨m, rfl⟩ := hk; exact ⟨m - 12, by ring⟩)
  have e : ((k - 24 : ℤ) : ℝ) * φ = k * φ - π := by push_cast; unfold φ; ring
  rw [e, cos_sub_pi] at h
  linarith

/-- 回し：行は `(0, 0, 1)`・`(cos φ, sin φ, 0)`・`(−sin φ, cos φ, 0)`。 -/
def A12 : M3 := !![0, 0, 1; cos φ, sin φ, 0; -sin φ, cos φ, 0]

set_option linter.flexible false in -- 成分ごとの simp のあと ring1 か linear_combination（apQ_orth と同じ形）
theorem A12_orth : A12ᵀ * A12 = 1 := by
  have h := sin_sq_add_cos_sq φ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A12, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem A12_SO : A12 ∈ SO3 := by
  have h := sin_sq_add_cos_sq φ
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 A12_orth, ?_⟩
  rw [Matrix.det_fin_three]
  simp [A12]
  linear_combination h

/-- 辺 `S = 2 R cos φ`。 -/
def S : ℝ := 2 * circR 12 * cos φ

/-- 厚み `h = antiH 12`。 -/
def H : ℝ := antiH 12

/-- 並進 `(t, 0, 0)`。 -/
def tx (t : ℝ) : E3 := WithLp.toLp 2 ![t, 0, 0]

/-- 駒 `i` の置き方：`x ↦ A12 x + (−S/2 + h/2 + i h, 0, 0)`。 -/
def gp (i : ℕ) : Motion := UpperG.place A12 A12_orth (tx (-S / 2 + H / 2 + i * H))

theorem gp_apply (i : ℕ) (y : E3) :
    gp i y 0 = y 2 + (-S / 2 + H / 2 + i * H) ∧
    gp i y 1 = cos φ * y 0 + sin φ * y 1 ∧
    gp i y 2 = -sin φ * y 0 + cos φ * y 1 := by
  simp [gp, UpperG.place_apply, A12, tx, Fin.sum_univ_three]

/-- 平面の一次式 `a y₀ + b y₁ ≤ M` は、頂点で成り立てば駒全体で成り立つ。 -/
theorem hull_lin {a b M : ℝ} (h : ∀ n : ℕ, a * apVert 12 n 0 + b * apVert 12 n 1 ≤ M) :
    ∀ y ∈ antiprism 12, a * y 0 + b * y 1 ≤ M := by
  rw [antiprism_eq_convexHull (by norm_num)]
  have hlin : IsLinearMap ℝ (fun y : E3 => a * y 0 + b * y 1) :=
    ⟨fun x y => by simp only [PiLp.add_apply]; ring,
      fun c x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩
  intro y hy
  exact convexHull_min (by rintro _ ⟨n, _, rfl⟩; exact h n) (convex_halfSpace_le hlin M) hy

theorem circR12_nonneg : 0 ≤ circR 12 := circR_nonneg (by norm_num)

/-- 頂点の新しい `y`：`R cos((2n−1)φ)`。 -/
theorem vert_y (n : ℕ) :
    cos φ * apVert 12 n 0 + sin φ * apVert 12 n 1 = circR 12 * cos (((2 * n - 1 : ℤ) : ℝ) * φ) := by
  rw [apVert_0, apVert_1]
  have e : ((2 * n - 1 : ℤ) : ℝ) * φ = n * (π / (12 : ℕ)) - φ := by push_cast; unfold φ; ring
  rw [e, cos_sub]; ring

/-- 頂点の新しい `z`：`R cos((2n−13)φ)`。 -/
theorem vert_z (n : ℕ) :
    -sin φ * apVert 12 n 0 + cos φ * apVert 12 n 1 =
      circR 12 * cos (((2 * n - 13 : ℤ) : ℝ) * φ) := by
  rw [apVert_0, apVert_1]
  have e : ((2 * n - 13 : ℤ) : ℝ) * φ = (n * (π / (12 : ℕ)) - φ) - π / 2 := by
    push_cast; unfold φ; ring
  rw [e, cos_sub_pi_div_two, sin_sub]; ring

theorem odd_sub (n : ℕ) (c : ℤ) (hc : Odd c) : Odd (2 * (n : ℤ) - c) := by
  obtain ⟨m, rfl⟩ := hc; exact ⟨n - m - 1, by ring⟩

/-- 駒の点の新しい `y`・`z` は `[−S/2, S/2]`。 -/
theorem horiz_bound {a b : ℝ} (hv : ∀ n : ℕ, ∃ k : ℤ, Odd k ∧
      a * apVert 12 n 0 + b * apVert 12 n 1 = circR 12 * cos (k * φ)) :
    ∀ y ∈ antiprism 12, |a * y 0 + b * y 1| ≤ S / 2 := by
  have hR := circR12_nonneg
  have key : ∀ n : ℕ, |a * apVert 12 n 0 + b * apVert 12 n 1| ≤ S / 2 := fun n => by
    obtain ⟨k, hk, e⟩ := hv n
    rw [e, abs_mul, abs_of_nonneg hR, S]
    have := mul_le_mul_of_nonneg_left (abs_cos_odd k hk) hR
    linarith
  intro y hy
  rw [abs_le]
  constructor
  · have h := hull_lin (a := -a) (b := -b) (M := S / 2)
      (fun n => by have := (abs_le.1 (key n)).1; linarith) y hy
    linarith
  · exact hull_lin (fun n => (abs_le.1 (key n)).2) y hy

/-! ## 数の評価 -/

theorem H_le : H ≤ 8661 / 10000 := by
  have hn := anti_norm (m := 12) (by norm_num)
  have hp := antiH_pos (m := 12) (by norm_num)
  unfold H
  nlinarith [sq_nonneg (circR 12 - inr 12)]

theorem H_pos : 0 < H := antiH_pos (by norm_num)

theorem S_ge : 377 / 100 ≤ S := by
  have hp := pi_pos
  have hp2 := pi_lt_d2
  have hs := sin_pi_div_pos (m := 12) (by norm_num)
  have e12 : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [e12] at hs
  have hsle : sin (π / 12) ≤ π / 12 := sin_le (by positivity)
  have hR : 1904 / 1000 ≤ circR 12 := by
    rw [circR, e12, le_div_iff₀ (by positivity)]
    nlinarith
  have hc : 99138 / 100000 ≤ cos φ := by
    have := one_sub_sq_div_two_le_cos (x := φ)
    unfold φ at this ⊢
    nlinarith
  unfold S
  nlinarith

theorem S_pos : 0 < S := by linarith [S_ge]

/-- `n ≤ 4` なら `n h ≤ S`。 -/
theorem nH_le {n : ℕ} (hn : n ≤ 4) : (n : ℝ) * H ≤ S := by
  have h4 : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  nlinarith [H_le, S_ge, H_pos]

/-! ## 平面で分ける（ずらした平面） -/

/-- 平面 `n0 · x = d` の両側にある 2 つの集合の内部は交わらない（`UpperG.disjoint_of_plane` の写し）。 -/
theorem disjoint_of_plane_off {n0 : E3} (hn0 : n0 ≠ 0) {d : ℝ} (A B : Set E3)
    (hA : ∀ p ∈ A, Polytope.dot n0 p ≤ d) (hB : ∀ p ∈ B, d ≤ Polytope.dot n0 p) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  obtain ⟨ε, hε, hballA⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hzA)
  obtain ⟨δ, hδ, hballB⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hzB)
  have hn : 0 < ‖n0‖ := norm_pos_iff.2 hn0
  have hnn : 0 < Polytope.dot n0 n0 := by rw [UpperG.dot_self_eq]; positivity
  have hdist : ∀ c : ℝ, dist (z + c • n0) z = |c| * ‖n0‖ := fun c => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hv : ∀ c : ℝ, Polytope.dot n0 (z + c • n0) = Polytope.dot n0 z + c * Polytope.dot n0 n0 :=
    fun c => by rw [PolyLP.dot_add, PolyLP.dot_smul]
  set a := ε / (2 * ‖n0‖) with ha
  set b := δ / (2 * ‖n0‖) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have h1 := hA _ (hballA (show z + a • n0 ∈ Metric.ball z ε by
    have : a * ‖n0‖ = ε / 2 := by rw [ha]; field_simp
    rw [Metric.mem_ball, hdist, abs_of_pos ha0, this]
    linarith))
  have h2 := hB _ (hballB (show z + (-b) • n0 ∈ Metric.ball z δ by
    have : b * ‖n0‖ = δ / 2 := by rw [hb]; field_simp
    rw [Metric.mem_ball, hdist, abs_neg, abs_of_pos hb0, this]
    linarith))
  rw [hv] at h1 h2
  have := mul_pos ha0 hnn
  have := mul_pos hb0 hnn
  nlinarith

/-- 法線 `e₀`。 -/
def e0 : E3 := WithLp.toLp 2 ![1, 0, 0]

theorem dot_e0 (p : E3) : Polytope.dot e0 p = p 0 := by
  simp [Polytope.dot, e0, Fin.sum_univ_three]

theorem e0_ne : e0 ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 => v 0) h
  simp [e0] at this

/-! ## 上界 -/

theorem gp_image {n i : ℕ} (hn : n ≤ 4) (hi : i < n) : gp i '' antiprism 12 ⊆ S • cube := by
  rintro _ ⟨y, hy, rfl⟩
  apply mem_smul_cube S_pos
  obtain ⟨g0, g1, g2⟩ := gp_apply i y
  have hHn := nH_le hn
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hH := H_pos
  intro c
  fin_cases c
  · change |gp i y 0| ≤ S / 2
    rw [g0, abs_le]
    have hz := abs_le.1 hy.1
    have hi0 : (0 : ℝ) ≤ i := by positivity
    constructor
    · unfold H at *; nlinarith [hz.1]
    · unfold H at *; nlinarith [hz.2]
  · change |gp i y 1| ≤ S / 2
    rw [g1]
    exact horiz_bound (fun n => ⟨2 * n - 1, odd_sub n 1 odd_one, vert_y n⟩) y hy
  · change |gp i y 2| ≤ S / 2
    rw [g2]
    exact horiz_bound (fun n => ⟨2 * n - 13, odd_sub n 13 (by decide), vert_z n⟩) y hy

theorem gp_disj {i j : ℕ} (hij : i < j) :
    Disjoint (interior (gp i '' antiprism 12)) (interior (gp j '' antiprism 12)) := by
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hH := H_pos
  refine disjoint_of_plane_off e0_ne (d := -S / 2 + (i + 1) * H) _ _ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [dot_e0, (gp_apply i y).1]
    have := (abs_le.1 hy.1).2
    unfold H at *; linarith
  · rintro _ ⟨y, hy, rfl⟩
    rw [dot_e0, (gp_apply j y).1]
    have := (abs_le.1 hy.1).1
    unfold H at *; nlinarith

/-- **上界：** `n ≤ 4` 個の正十二反角柱は辺 `2 R cos(π/24)` の立方体に入る。 -/
theorem ap12_fits_le4 {n : ℕ} (hn : n ≤ 4) :
    Fits (antiprism 12) cube n (2 * circR 12 * cos (π / 24)) := by
  refine ⟨fun i => gp i, fun i => UpperG.place_proper A12_SO _, fun i => gp_image hn i.2,
    fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact gp_disj h
  · exact (gp_disj h).symm

end Ap12Plateau

/-- **ap12incub_n03 の上界：** 3 個が辺 `2 R cos(π/24)` の立方体に入る。 -/
theorem ap12incub_n03_upper : Fits (antiprism 12) cube 3 (2 * circR 12 * cos (π / 24)) :=
  Ap12Plateau.ap12_fits_le4 (by norm_num)

/-- **ap12incub_n04 の上界：** 4 個が辺 `2 R cos(π/24)` の立方体に入る。 -/
theorem ap12incub_n04_upper : Fits (antiprism 12) cube 4 (2 * circR 12 * cos (π / 24)) :=
  Ap12Plateau.ap12_fits_le4 (by norm_num)

end

end PackLean.NS5L
