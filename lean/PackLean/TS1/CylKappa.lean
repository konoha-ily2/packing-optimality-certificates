import PackLean.TS1.CylEnd
import PackLean.TS1.CylTree3K

/-!
# TS1e 段 3：側面の主張を上の端 `κ = 1 + 1/√2` ちょうどで（2026-12-07）

設計と下見は `plan/TS1_theory_map.md` 20 節（`pp/ts1/ts1e_stage3.py`）。

`r = κ` では軸をそろえた向き `a = (0, 0, 1)` で `F = 1`（等号）なので、区間の木だけでは扱えない。
向きを 2 つに分ける：

* **外側** `a₂ ≥ 1/5`：`r* = ⌈κD⌉/D ≥ κ` の 1 点の 2 次元の木（`CylTree3K.lean`、節 161・葉 81）で
  `F < 1`（`side_topK`）。
* **内側** `a₂ ≤ 1/5`：手の補題 `side_inner`（`r = κ` で `F ≤ 1`）。ここでは 0 で切る所は働かず、符号
  `(−, −)` がほかの符号を上から抑え、`F₋₋ = |a × w|² = E₁² + E₂² + E₃²`、
  `E₁ = a₃d₁ + a₁d₃ = c·a₃ + a₃(1 − q₁) + κa₁(1 − a₃) − a₁ρ`（`c = 1/√2`、`ρ = √(a₁² + a₂²)`）。
  平方根を多項式で挟むと `0 ≤ Eᵢ ≤ c − eᵢ`、`e₁ + e₂ ≥ (4/5)ρ²`、`|E₃| ≤ (73/100)ρ` で
  `F ≤ 1 − (2c·4/5 − 1/8 − 0.5329)ρ² ≤ 1`。

どちらも端点への帰着 `fR_le_of_endpoint`（`M = 1`）で `1 ≤ r ≤ κ` の全体へ：`side_sorted_kappa`
（`F ≤ 1`、等号あり）。円柱の定理では `s < 2L` の側が狭義なので `≤ 1` で足りる（`CylSide.lean`）。
-/

namespace PackLean.TS1

open Real

noncomputable section

/-! ## 1. 定数 `κ = 1 + 1/√2` と上の端 `r*` -/

theorem inv_sqrt2_sq : 2 * (1 / √2 : ℝ) ^ 2 = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- 上の端 `r* = rTopK / D`（`⌈κD⌉/D`）。 -/
def rStarK : ℝ := (rTopK : ℝ) / (D : ℝ)

theorem kappa_le_rStarK : 1 + 1 / √2 ≤ rStarK := by
  have hc : (0 : ℝ) < 1 / √2 := by positivity
  have h2 := inv_sqrt2_sq
  have e : rStarK = 1 + 777472127994 / 1099511627776 := by
    unfold rStarK; norm_num [rTopK, D]
  rw [e]
  generalize (1 / √2 : ℝ) = c at hc h2 ⊢
  by_contra h
  push_neg at h
  nlinarith [mul_pos (show (0 : ℝ) < c - 777472127994 / 1099511627776 by linarith)
    (show (0 : ℝ) < c + 777472127994 / 1099511627776 by linarith)]

/-! ## 2. 外側：`a₂ ≥ 1/5` は木 -/

/-- **外側の木**：`r*` の 1 点、`a₂ ≥ 1/5` で、並べた向きの側面の主張（`chk_rootK`）。 -/
theorem side_topK {a1 a2 a3 σ1 σ2 : ℝ} (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (h5 : 1 / 5 ≤ a2)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1) : fR a1 a2 a3 rStarK σ1 σ2 < 1 := by
  refine chk_sound 12 rootK chk_rootK a1 a2 rStarK ?_ a3 σ1 σ2 h0 h12 h23 hu hσ1 hσ2
  have hD : (D : ℝ) = 1099511627776 := by norm_num [D]
  have q1 : a1 ^ 2 ≤ 1 / 3 := by nlinarith
  have q2 : a2 ^ 2 ≤ 1 / 2 := by nlinarith
  have h2 : 0 ≤ a2 := by linarith
  have er : (D : ℝ) * rStarK = (rTopK : ℝ) := by
    unfold rStarK; field_simp [D_pos.ne']
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [rootK, hD]; push_cast; positivity
  · simp only [rootK, hD]; push_cast; nlinarith
  · simp only [rootK, hD]; push_cast; linarith
  · simp only [rootK, hD]; push_cast; nlinarith
  · simp only [rootK]; rw [er]
  · simp only [rootK]; rw [er]

/-! ## 3. 内側：`a₂ ≤ 1/5` は手の補題 -/

/-- `1 − u/2 − u²/2 ≤ √(1 − u) ≤ 1 − u/2`（`0 ≤ u ≤ 1`）。 -/
theorem sqrt_one_sub_bounds {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    1 - u / 2 - u ^ 2 / 2 ≤ √(1 - u) ∧ √(1 - u) ≤ 1 - u / 2 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h1)) (show 0 ≤ u + 3 by linarith)]
  · exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg u]⟩

/-- `0 ≤ t ≤ b` なら `t² ≤ b·t`。 -/
theorem sq_le_mul_of_le {t b : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ b) : t ^ 2 ≤ b * t := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

/-- 1 つの成分の見積もり：`0 ≤ E ≤ c − e`、`0 ≤ e ≤ ρ/4`。`E = a₃d + a·d₃` を開いた形で。 -/
theorem inner_E {c a a3 p ρ : ℝ} (hc : 0 < c) (hcl : 707 / 1000 ≤ c) (hch : c ≤ 708 / 1000)
    (ha0 : 0 ≤ a) (ha5 : a ≤ 1 / 5) (haρ : a ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ3 : ρ ≤ 3 / 10)
    (h3l : 19 / 20 ≤ a3) (h31 : a3 ≤ 1) (h3u : a3 ≤ 1 - ρ ^ 2 / 2) (h3t : 1 - a3 ≤ 27 / 50 * ρ ^ 2)
    (hp0 : 0 ≤ 1 - p) (hp : 1 - p ≤ 13 / 25 * a ^ 2) :
    0 ≤ c * a3 + a3 * (1 - p) + (1 + c) * a * (1 - a3) - a * ρ ∧
    c * a3 + a3 * (1 - p) + (1 + c) * a * (1 - a3) - a * ρ
      ≤ c - (a * ρ - 13 / 25 * a ^ 2 + 4 / 25 * ρ ^ 2) ∧
    0 ≤ a * ρ - 13 / 25 * a ^ 2 + 4 / 25 * ρ ^ 2 ∧
    a * ρ - 13 / 25 * a ^ 2 + 4 / 25 * ρ ^ 2 ≤ ρ / 4 := by
  have h3 : 0 ≤ a3 := by linarith
  have hw0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hca0 : 0 ≤ c * a := mul_nonneg hc.le ha0
  have hca : c * a ≤ c * (1 / 5) := mul_le_mul_of_nonneg_left ha5 hc.le
  have hκa : (1 + c) * a ≤ 427 / 1250 := by linarith
  have hκa0 : 0 ≤ (1 + c) * a := by linarith
  have k1 : c * a3 ≤ c * (1 - ρ ^ 2 / 2) := mul_le_mul_of_nonneg_left h3u hc.le
  have k2 : a3 * (1 - p) ≤ 1 - p := mul_le_of_le_one_left hp0 h31
  have k4 : (1 + c) * a * (1 - a3) ≤ 427 / 1250 * (27 / 50 * ρ ^ 2) :=
    mul_le_mul hκa h3t (by linarith) (by norm_num)
  have k5 : 707 / 1000 * ρ ^ 2 ≤ c * ρ ^ 2 := mul_le_mul_of_nonneg_right hcl hw0
  have m1 : 0 ≤ a3 * (1 - p) := mul_nonneg h3 hp0
  have m2 : 0 ≤ (1 + c) * a * (1 - a3) := mul_nonneg hκa0 (by linarith)
  have m3 : 707 / 1000 * (19 / 20) ≤ c * a3 := mul_le_mul hcl h3l (by norm_num) hc.le
  have m4 : a * ρ ≤ 1 / 5 * (3 / 10) := mul_le_mul ha5 hρ3 hρ0 (by norm_num)
  have n1 : a * a ≤ a * ρ := mul_le_mul_of_nonneg_left haρ ha0
  have n2 : a * ρ ≤ 1 / 5 * ρ := mul_le_mul_of_nonneg_right ha5 hρ0
  have n3 : ρ * ρ ≤ ρ * (3 / 10) := mul_le_mul_of_nonneg_left hρ3 hρ0
  have n4 : 0 ≤ a * a := mul_nonneg ha0 ha0
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **内側の補題**：`0 ≤ a₁ ≤ a₂ ≤ 1/5`、`|a| = 1`、`c > 0`、`2c² = 1` なら `r = 1 + c` で `F ≤ 1`
（等号は `a₁ = a₂ = 0`）。 -/
theorem side_inner {a1 a2 a3 σ1 σ2 c : ℝ} (hc : 0 < c) (hc2 : 2 * c ^ 2 = 1)
    (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) (h5 : a2 ≤ 1 / 5) (h3 : 0 ≤ a3)
    (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1) :
    fR a1 a2 a3 (1 + c) σ1 σ2 ≤ 1 := by
  have hcl : 707 / 1000 ≤ c := by nlinarith
  have hch : c ≤ 708 / 1000 := by nlinarith
  have hy0 : 0 ≤ a2 := le_trans h0 h12
  have hx5 : a1 ≤ 1 / 5 := le_trans h12 h5
  have hx2 : a1 ^ 2 ≤ 1 / 25 := by nlinarith
  have hy2 : a2 ^ 2 ≤ 1 / 25 := by nlinarith
  have sx := sq_nonneg a1
  have sy := sq_nonneg a2
  -- 平方根を多項式で挟む
  obtain ⟨hpl, hpu⟩ := sqrt_one_sub_bounds sx (by linarith)
  obtain ⟨hql, hqu⟩ := sqrt_one_sub_bounds sy (by linarith)
  have hw0 : 0 ≤ a1 ^ 2 + a2 ^ 2 := by positivity
  have hw1 : a1 ^ 2 + a2 ^ 2 ≤ 2 / 25 := by linarith
  obtain ⟨hzl, hzu⟩ := sqrt_one_sub_bounds hw0 (by linarith)
  have hz : √(1 - (a1 ^ 2 + a2 ^ 2)) = a3 := by
    rw [show 1 - (a1 ^ 2 + a2 ^ 2) = a3 ^ 2 by linarith]; exact Real.sqrt_sq h3
  rw [hz] at hzl hzu
  have hρ0 : 0 ≤ √(a1 ^ 2 + a2 ^ 2) := Real.sqrt_nonneg _
  have hρ2 : √(a1 ^ 2 + a2 ^ 2) ^ 2 = a1 ^ 2 + a2 ^ 2 := Real.sq_sqrt hw0
  have hxρ : a1 ≤ √(a1 ^ 2 + a2 ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hyρ : a2 ≤ √(a1 ^ 2 + a2 ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hρs : √(a1 ^ 2 + a2 ^ 2) ≤ a1 + a2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg h0 hy0]⟩
  unfold fR
  generalize √(1 - a1 ^ 2) = p at hpl hpu ⊢
  generalize √(1 - a2 ^ 2) = q at hql hqu ⊢
  generalize √(a1 ^ 2 + a2 ^ 2) = ρ at hρ0 hρ2 hxρ hyρ hρs ⊢
  have hW0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hW1 : ρ ^ 2 ≤ 2 / 25 := by linarith
  have hρ3 : ρ ≤ 3 / 10 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul'' h h (by norm_num) (by norm_num)
    linarith
  have hW2 : (a1 ^ 2 + a2 ^ 2) ^ 2 ≤ 2 / 25 * (a1 ^ 2 + a2 ^ 2) := sq_le_mul_of_le hw0 hw1
  have hx4 : (a1 ^ 2) ^ 2 ≤ 1 / 25 * a1 ^ 2 := sq_le_mul_of_le sx hx2
  have hy4 : (a2 ^ 2) ^ 2 ≤ 1 / 25 * a2 ^ 2 := sq_le_mul_of_le sy hy2
  have h31 : a3 ≤ 1 := by linarith
  have h3l : 19 / 20 ≤ a3 := by linarith
  have h3u : a3 ≤ 1 - ρ ^ 2 / 2 := by linarith
  have h3t : 1 - a3 ≤ 27 / 50 * ρ ^ 2 := by linarith
  have hp0 : 0 ≤ 1 - p := by linarith
  have hq0 : 0 ≤ 1 - q := by linarith
  have hp : 1 - p ≤ 13 / 25 * a1 ^ 2 := by linarith
  have hq : 1 - q ≤ 13 / 25 * a2 ^ 2 := by linarith
  -- 0 で切る所は働かない
  have hcx0 : 0 ≤ c * a1 := mul_nonneg hc.le h0
  have hcy0 : 0 ≤ c * a2 := mul_nonneg hc.le hy0
  have hcx : c * a1 ≤ c * (1 / 5) := mul_le_mul_of_nonneg_left hx5 hc.le
  have hcy : c * a2 ≤ c * (1 / 5) := mul_le_mul_of_nonneg_left h5 hc.le
  have hcz : c * a3 ≤ c * 1 := mul_le_mul_of_nonneg_left h31 hc.le
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = 1 + c - (p + (1 + c) * a1 / 2) := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = 1 + c - (q + (1 + c) * a2 / 2) := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d3, d3 = 1 + c - (ρ + (1 + c) * a3 / 2) := ⟨_, rfl⟩
  have hd1p : 0 ≤ d1 := by rw [hd1]; linarith
  have hd2p : 0 ≤ d2 := by rw [hd2]; linarith
  have hd3l : 1 / 2 ≤ d3 := by rw [hd3]; linarith
  have hd1u : d1 ≤ 3 / 4 := by rw [hd1]; linarith
  have hd2u : d2 ≤ 3 / 4 := by rw [hd2]; linarith
  have b1 : bR (1 + c) p a1 = d1 := by
    unfold bR; rw [← hd1]; exact max_eq_left hd1p
  have b2 : bR (1 + c) q a2 = d2 := by
    unfold bR; rw [← hd2]; exact max_eq_left hd2p
  have b3 : bR (1 + c) ρ a3 = d3 := by
    unfold bR; rw [← hd3]; exact max_eq_left (by linarith)
  rw [b1, b2, b3]
  -- 符号 (−, −) が上から抑える
  have t1 : 0 ≤ a1 * d1 := mul_nonneg h0 hd1p
  have t2 : 0 ≤ a2 * d2 := mul_nonneg hy0 hd2p
  have t3 : a1 * d1 ≤ 1 / 5 * (3 / 4) := mul_le_mul hx5 hd1u hd1p (by norm_num)
  have t4 : a2 * d2 ≤ 1 / 5 * (3 / 4) := mul_le_mul h5 hd2u hd2p (by norm_num)
  have t5 : 19 / 20 * (1 / 2) ≤ a3 * d3 := mul_le_mul h3l hd3l (by norm_num) h3
  have hm : -(a1 * d1 + a2 * d2) ≤ σ1 * (a1 * d1) + σ2 * (a2 * d2) := by
    rcases hσ1 with rfl | rfl <;> rcases hσ2 with rfl | rfl <;> linarith
  have hdom : (a3 * d3 - (a1 * d1 + a2 * d2)) ^ 2
      ≤ (σ1 * (a1 * d1) + σ2 * (a2 * d2) + a3 * d3) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  suffices h : d1 ^ 2 + d2 ^ 2 + d3 ^ 2 - (a3 * d3 - (a1 * d1 + a2 * d2)) ^ 2 ≤ 1 by linarith
  -- F₋₋ = |a × w|²
  have hid : d1 ^ 2 + d2 ^ 2 + d3 ^ 2 - (a3 * d3 - (a1 * d1 + a2 * d2)) ^ 2
      = (a3 * d1 + a1 * d3) ^ 2 + (a3 * d2 + a2 * d3) ^ 2 + (a1 * d2 - a2 * d1) ^ 2 := by
    linear_combination (-(d1 ^ 2 + d2 ^ 2 + d3 ^ 2)) * hu
  rw [hid]
  have hE1 : a3 * d1 + a1 * d3 = c * a3 + a3 * (1 - p) + (1 + c) * a1 * (1 - a3) - a1 * ρ := by
    rw [hd1, hd3]; ring
  have hE2 : a3 * d2 + a2 * d3 = c * a3 + a3 * (1 - q) + (1 + c) * a2 * (1 - a3) - a2 * ρ := by
    rw [hd2, hd3]; ring
  have hE3 : a1 * d2 - a2 * d1 = c * (a1 - a2) + a1 * (1 - q) - a2 * (1 - p) := by
    rw [hd1, hd2]; ring
  obtain ⟨A1, A2, A3, A4⟩ := inner_E hc hcl hch h0 hx5 hxρ hρ0 hρ3 h3l h31 h3u h3t hp0 hp
  obtain ⟨B1, B2, B3, B4⟩ := inner_E hc hcl hch hy0 h5 hyρ hρ0 hρ3 h3l h31 h3u h3t hq0 hq
  rw [← hE1] at A1 A2
  rw [← hE2] at B1 B2
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = a1 * ρ - 13 / 25 * a1 ^ 2 + 4 / 25 * ρ ^ 2 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2, e2 = a2 * ρ - 13 / 25 * a2 ^ 2 + 4 / 25 * ρ ^ 2 := ⟨_, rfl⟩
  rw [← he1] at A2 A3 A4
  rw [← he2] at B2 B3 B4
  have s1 : (a3 * d1 + a1 * d3) ^ 2 ≤ (c - e1) ^ 2 := pow_le_pow_left₀ A1 A2 2
  have s2 : (a3 * d2 + a2 * d3) ^ 2 ≤ (c - e2) ^ 2 := pow_le_pow_left₀ B1 B2 2
  have s3 : e1 ^ 2 ≤ (ρ / 4) ^ 2 := pow_le_pow_left₀ A3 A4 2
  have s4 : e2 ^ 2 ≤ (ρ / 4) ^ 2 := pow_le_pow_left₀ B3 B4 2
  -- e₁ + e₂ ≥ (4/5)ρ²
  have u1 : ρ * ρ ≤ ρ * (a1 + a2) := mul_le_mul_of_nonneg_left hρs hρ0
  have hsum : 4 / 5 * ρ ^ 2 ≤ e1 + e2 := by rw [he1, he2]; linarith
  have kce : 707 / 1000 * (4 / 5 * ρ ^ 2) ≤ c * (e1 + e2) :=
    mul_le_mul hcl hsum (by positivity) hc.le
  -- |E₃| ≤ (73/100)ρ
  have v1 : c * a1 ≤ c * a2 := mul_le_mul_of_nonneg_left h12 hc.le
  have v2 : a1 * (1 - q) ≤ 1 / 5 * (13 / 25 * a2 ^ 2) := mul_le_mul hx5 hq hq0 (by norm_num)
  have v3 : a2 * (1 - p) ≤ 1 / 5 * (13 / 25 * a1 ^ 2) := mul_le_mul h5 hp hp0 (by norm_num)
  have v4 : a2 * a2 ≤ 1 / 5 * a2 := mul_le_mul_of_nonneg_right h5 hy0
  have v5 : a1 * a1 ≤ 1 / 5 * a1 := mul_le_mul_of_nonneg_right hx5 h0
  have v6 : 0 ≤ a1 * (1 - q) := mul_nonneg h0 hq0
  have v7 : 0 ≤ a2 * (1 - p) := mul_nonneg hy0 hp0
  have v8 : c * a2 ≤ 708 / 1000 * a2 := mul_le_mul_of_nonneg_right hch hy0
  have s5 : (a1 * d2 - a2 * d1) ^ 2 ≤ (73 / 100 * ρ) ^ 2 := by
    rw [hE3]; exact sq_le_sq' (by linarith) (by linarith)
  linarith

/-! ## 4. 合わせて：`1 ≤ r ≤ κ` -/

/-- **並べた向きの側面の主張、上の端 `κ = 1 + 1/√2` ちょうど**：`0 ≤ a₁ ≤ a₂ ≤ a₃`、`|a| = 1`、
`1 ≤ r ≤ 1 + 1/√2`、`σ = ±1` なら `F ≤ 1`（`r = κ`・`a = (0, 0, 1)` で等号）。 -/
theorem side_sorted_kappa {a1 a2 a3 r σ1 σ2 : ℝ} (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hr1 : 1 ≤ r) (hr2 : r ≤ 1 + 1 / √2)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1) : fR a1 a2 a3 r σ1 σ2 ≤ 1 := by
  have h2 : 0 ≤ a2 := le_trans h0 h12
  have h3 : 0 ≤ a3 := le_trans h2 h23
  rcases le_total a2 (1 / 5) with h5 | h5
  · exact fR_le_of_endpoint h0 h2 h3 hu hr1 hr2 (by norm_num) hσ1 hσ2
      (fun _ _ hτ1 hτ2 => side_inner (by positivity) inv_sqrt2_sq h0 h12 h5 h3 hu hτ1 hτ2)
  · exact fR_le_of_endpoint h0 h2 h3 hu hr1 (le_trans hr2 kappa_le_rStarK) (by norm_num) hσ1 hσ2
      (fun _ _ hτ1 hτ2 => (side_topK h0 h12 h23 hu h5 hτ1 hτ2).le)

end

#print axioms side_inner
#print axioms side_topK
#print axioms side_sorted_kappa

end PackLean.TS1
