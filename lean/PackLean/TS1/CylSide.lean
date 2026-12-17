import PackLean.TS1.CylKappa
import PackLean.TS1.CapDisc
import PackLean.NS5L.StackUpper

/-!
# TS1A2：円柱を含む駒 2 個の立方体の容器の下界 `s* ≥ 2L`（m によらない、2026-12-06）

設計 `plan/TS1_theory_map.md` 14 節。

**主定理** `cyl_not_fitsWith_two`：駒 `K` が円柱 `{x₀² + x₁² ≤ ρ², |x₂| ≤ L/2}` を含み、`ρ ≤ L ≤ (1 + 1/√2)ρ`
なら、辺 `s < 2L` の立方体に `K` は 2 個入らない（鏡映込み、どの置き方の集まりでも）。

1. 側面（`cyl_side`）：入る置き方では `g⁻¹ 0` は軸から `ρ` 未満。面ごとの中心の補題 `face_bound` を
   水平の単位ベクトル `β = (y₀, y₁, 0)/|·|` に当て、`b = Rβ`・`a = R e₂`（直交する 2 つの単位ベクトル）で
   `Σ|bᵢ|Bᵢ < 1` に帰着。ベッセルの不等式 `(a·w)² + (b·w)² ≤ |w|²` と、向きを並べ替えて
   端点への帰着と、外側の木＋内側の手の補題（`TS1/CylKappa.lean`・`side_sorted_kappa`、`F ≤ 1`）で示す
   （12/07 の TS1e 段 3 で、上の端を 341/200 から `1 + 1/√2` ちょうどに。側面の主張は `≤ 1` になり、
   狭義は `s < 2L` の側から出る。段 2 は `side_sorted_1705`、その前は 3 次元の木 `side_sorted`）。
2. 上下の面：`TS1.cap_face_disc_k`（`L ≤ (1 + 1/√2)ρ`、`TS1/CapDisc.lean`）。
3. 中心は開いた円柱の中なので `K` の内部、共通点の補題 `not_fitsWith_two_of_centre`。

当てはめ：正 `m` 角柱（`prism_two_lower`、`inr m ≤ L ≤ (1 + 1/√2)inr m`）と正 `m` 反角柱
（`antiprism_two_lower`、`inr m ≤ antiH m ≤ (1 + 1/√2)inr m`）。等号：`m = 4j` の角柱は
`prism_fits_two_stack` と合わせて `IsMinEdge (prism (4j) L) cube 2 (2L)`（`prism_four_mul_isMinEdge`）。
-/

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L Finset
open scoped Pointwise

noncomputable section

/-! ## 1. 向きを並べなくてよい形 -/

/-- `Bᵢ` を向きの成分 `x` の関数として。 -/
def Pf (r x : ℝ) : ℝ := bR r (√(1 - x ^ 2)) x

/-- 符号つきの側面の量。 -/
def Q (r x1 x2 x3 e1 e2 e3 : ℝ) : ℝ :=
  Pf r x1 ^ 2 + Pf r x2 ^ 2 + Pf r x3 ^ 2
    - (e1 * (x1 * Pf r x1) + e2 * (x2 * Pf r x2) + e3 * (x3 * Pf r x3)) ^ 2

theorem pm_sq {e : ℝ} (h : e = 1 ∨ e = -1) : e ^ 2 = 1 := by rcases h with rfl | rfl <;> norm_num

theorem Q_sorted {x1 x2 x3 r e1 e2 e3 : ℝ} (h0 : 0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (hu : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1) (hr1 : 1 ≤ r) (hr2 : r ≤ 1 + 1 / √2)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1) :
    Q r x1 x2 x3 e1 e2 e3 ≤ 1 := by
  have pm : ∀ {u v : ℝ}, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → (u * v = 1 ∨ u * v = -1) := by
    intro u v hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num
  have h := side_sorted_kappa h0 h12 h23 hu hr1 hr2 (pm he1 he3) (pm he2 he3)
  have e3sq := pm_sq he3
  have hs : √(x1 ^ 2 + x2 ^ 2) = √(1 - x3 ^ 2) := by congr 1; linarith
  unfold fR at h
  rw [hs] at h
  unfold Q Pf
  have e : e1 * (x1 * bR r √(1 - x1 ^ 2) x1) + e2 * (x2 * bR r √(1 - x2 ^ 2) x2)
      + e3 * (x3 * bR r √(1 - x3 ^ 2) x3)
      = e3 * (e1 * e3 * (x1 * bR r √(1 - x1 ^ 2) x1) + e2 * e3 * (x2 * bR r √(1 - x2 ^ 2) x2)
      + x3 * bR r √(1 - x3 ^ 2) x3) := by
    linear_combination (-(e1 * (x1 * bR r √(1 - x1 ^ 2) x1) + e2 * (x2 * bR r √(1 - x2 ^ 2) x2))) * e3sq
  rw [e, mul_pow, e3sq, one_mul]
  exact h

/-- **側面の主張（並べない形）。** 成分が `0` 以上の単位ベクトル `x`、符号 `eᵢ = ±1`。 -/
theorem Q_any {x1 x2 x3 r e1 e2 e3 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (hu : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 1) (hr1 : 1 ≤ r) (hr2 : r ≤ 1 + 1 / √2)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (he3 : e3 = 1 ∨ e3 = -1) :
    Q r x1 x2 x3 e1 e2 e3 ≤ 1 := by
  rcases le_total x1 x2 with a | a <;> rcases le_total x2 x3 with b | b <;>
    rcases le_total x1 x3 with c | c
  · exact Q_sorted h1 a b hu hr1 hr2 he1 he2 he3
  · exact Q_sorted h1 a b hu hr1 hr2 he1 he2 he3
  · have := Q_sorted h1 c b (by linarith) hr1 hr2 he1 he3 he2
    unfold Q at this ⊢; linarith
  · have := Q_sorted h3 c a (by linarith) hr1 hr2 he3 he1 he2
    unfold Q at this ⊢; linarith
  · have := Q_sorted h2 a c (by linarith) hr1 hr2 he2 he1 he3
    unfold Q at this ⊢; linarith
  · have := Q_sorted h2 b c (by linarith) hr1 hr2 he2 he3 he1
    unfold Q at this ⊢; linarith
  · have := Q_sorted h3 b a (by linarith) hr1 hr2 he3 he2 he1
    unfold Q at this ⊢; linarith
  · have := Q_sorted h3 b a (by linarith) hr1 hr2 he3 he2 he1
    unfold Q at this ⊢; linarith

/-! ## 2. ベッセルの不等式と、実数の側面の不等式 -/

/-- 直交する 2 つの単位ベクトル `a, b` について `(a·w)² + (b·w)² ≤ |w|²`。 -/
theorem bessel3 (a0 a1 a2 b0 b1 b2 w0 w1 w2 : ℝ) (ha : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1)
    (hb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1) (hab : a0 * b0 + a1 * b1 + a2 * b2 = 0) :
    (a0 * w0 + a1 * w1 + a2 * w2) ^ 2 + (b0 * w0 + b1 * w1 + b2 * w2) ^ 2
      ≤ w0 ^ 2 + w1 ^ 2 + w2 ^ 2 := by
  set AW := a0 * w0 + a1 * w1 + a2 * w2
  set BW := b0 * w0 + b1 * w1 + b2 * w2
  set WW := w0 ^ 2 + w1 ^ 2 + w2 ^ 2
  set AA := a0 ^ 2 + a1 ^ 2 + a2 ^ 2
  set AB := a0 * b0 + a1 * b1 + a2 * b2
  set det := w0 * (a1 * b2 - a2 * b1) - w1 * (a0 * b2 - a2 * b0) + w2 * (a0 * b1 - a1 * b0)
  have key : WW - AW ^ 2 - BW ^ 2 = det ^ 2 := by
    linear_combination (-WW + BW ^ 2) * ha + (-WW * AA + AW ^ 2) * hb
      + (-2 * BW * AW + WW * AB) * hab
  nlinarith [sq_nonneg det]

/-- 符号 `±1`（0 は `+1`）。 -/
def sg (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sg_pm (x : ℝ) : sg x = 1 ∨ sg x = -1 := by unfold sg; split_ifs <;> simp

theorem sg_mul (x : ℝ) : sg x * x = |x| := by
  unfold sg; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h)]; ring

theorem sg_sq (x : ℝ) : sg x ^ 2 = 1 := pm_sq (sg_pm x)

theorem Pf_ge (r x : ℝ) : r - (√(1 - x ^ 2) + r * x / 2) ≤ Pf r x := le_max_left _ _

theorem Pf_nonneg (r x : ℝ) : 0 ≤ Pf r x := le_max_right _ _

/-- 単位ベクトルの成分の絶対値の和は 1 以上。 -/
theorem one_le_abs_sum {b0 b1 b2 : ℝ} (hb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1) :
    1 ≤ |b0| + |b1| + |b2| := by
  have h : ∀ x : ℝ, x ^ 2 ≤ 1 → x ^ 2 ≤ |x| := fun x hx => by
    have hx1 : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).1 hx
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have h0 := h b0 (by nlinarith [sq_nonneg b1, sq_nonneg b2])
  have h1 := h b1 (by nlinarith [sq_nonneg b0, sq_nonneg b2])
  have h2 := h b2 (by nlinarith [sq_nonneg b0, sq_nonneg b1])
  linarith

/-- **実数の側面の不等式。** 直交する単位ベクトル `a`（軸）と `b`、`s < 2L`、`ρ ≤ L ≤ (1 + 1/√2)ρ` なら
`s/2·Σ|bᵢ| − Σ|bᵢ|(ρ√(1−aᵢ²) + L/2·|aᵢ|) < ρ`。 -/
theorem side_real {ρ L s a0 a1 a2 b0 b1 b2 : ℝ} (hρ : 0 < ρ) (hL1 : ρ ≤ L) (hL2 : L ≤ (1 + 1 / √2) * ρ)
    (hs : s < 2 * L) (ha : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) (hb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1)
    (hab : a0 * b0 + a1 * b1 + a2 * b2 = 0) :
    s / 2 * (|b0| + |b1| + |b2|)
      - (|b0| * (ρ * √(1 - a0 ^ 2) + L / 2 * |a0|) + |b1| * (ρ * √(1 - a1 ^ 2) + L / 2 * |a1|)
        + |b2| * (ρ * √(1 - a2 ^ 2) + L / 2 * |a2|)) < ρ := by
  have hr1 : 1 ≤ L / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hr2 : L / ρ ≤ 1 + 1 / √2 := by rw [div_le_iff₀ hρ]; linarith
  have hL : L = L / ρ * ρ := by field_simp
  have hQ := Q_any (abs_nonneg a0) (abs_nonneg a1) (abs_nonneg a2)
    (by rw [sq_abs, sq_abs, sq_abs]; exact ha) hr1 hr2
    (e1 := sg a0 * sg b0) (e2 := sg a1 * sg b1) (e3 := sg a2 * sg b2)
    (by rcases sg_pm a0 with h | h <;> rcases sg_pm b0 with h' | h' <;> rw [h, h'] <;> norm_num)
    (by rcases sg_pm a1 with h | h <;> rcases sg_pm b1 with h' | h' <;> rw [h, h'] <;> norm_num)
    (by rcases sg_pm a2 with h | h <;> rcases sg_pm b2 with h' | h' <;> rw [h, h'] <;> norm_num)
  unfold Q at hQ
  have g0 := Pf_ge (L / ρ) |a0|
  have g1 := Pf_ge (L / ρ) |a1|
  have g2 := Pf_ge (L / ρ) |a2|
  have hq : ∀ x : ℝ, √(1 - |x| ^ 2) = √(1 - x ^ 2) := fun x => by rw [sq_abs]
  rw [hq] at g0 g1 g2
  generalize Pf (L / ρ) |a0| = P0 at hQ g0
  generalize Pf (L / ρ) |a1| = P1 at hQ g1
  generalize Pf (L / ρ) |a2| = P2 at hQ g2
  generalize L / ρ = r at hr1 hr2 hL g0 g1 g2
  generalize √(1 - a0 ^ 2) = m0 at g0 ⊢
  generalize √(1 - a1 ^ 2) = m1 at g1 ⊢
  generalize √(1 - a2 ^ 2) = m2 at g2 ⊢
  have hB := bessel3 a0 a1 a2 b0 b1 b2 (sg b0 * P0) (sg b1 * P1) (sg b2 * P2) ha hb hab
  have e1 : b0 * (sg b0 * P0) + b1 * (sg b1 * P1) + b2 * (sg b2 * P2)
      = |b0| * P0 + |b1| * P1 + |b2| * P2 := by
    rw [← sg_mul b0, ← sg_mul b1, ← sg_mul b2]; ring
  have e2 : a0 * (sg b0 * P0) + a1 * (sg b1 * P1) + a2 * (sg b2 * P2)
      = sg a0 * sg b0 * (|a0| * P0) + sg a1 * sg b1 * (|a1| * P1) + sg a2 * sg b2 * (|a2| * P2) := by
    rw [← sg_mul a0, ← sg_mul a1, ← sg_mul a2]
    linear_combination (-(a0 * sg b0 * P0)) * sg_sq a0 + (-(a1 * sg b1 * P1)) * sg_sq a1
      + (-(a2 * sg b2 * P2)) * sg_sq a2
  have e3 : (sg b0 * P0) ^ 2 + (sg b1 * P1) ^ 2 + (sg b2 * P2) ^ 2 = P0 ^ 2 + P1 ^ 2 + P2 ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sg_sq, sg_sq, sg_sq]; ring
  rw [e1, e2, e3] at hB
  generalize sg a0 * sg b0 * (|a0| * P0) + sg a1 * sg b1 * (|a1| * P1)
    + sg a2 * sg b2 * (|a2| * P2) = T at hB hQ
  have hT := sq_nonneg T
  have hsq : (|b0| * P0 + |b1| * P1 + |b2| * P2) ^ 2 ≤ 1 := by linarith
  have hX : |b0| * P0 + |b1| * P1 + |b2| * P2 ≤ 1 := by
    by_contra hc
    have : 1 < |b0| * P0 + |b1| * P1 + |b2| * P2 := lt_of_not_ge hc
    nlinarith
  -- Σ|b| ≥ 1
  have z0 := abs_nonneg b0
  have z1 := abs_nonneg b1
  have z2 := abs_nonneg b2
  have hS := one_le_abs_sum hb
  have k0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g0 hρ.le) z0
  have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 hρ.le) z1
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g2 hρ.le) z2
  have hC := mul_le_mul_of_nonneg_left hX hρ.le
  subst hL
  have hA : s / 2 * (|b0| + |b1| + |b2|) < r * ρ * (|b0| + |b1| + |b2|) :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith

/-! ## 3. 側面の補題 -/

/-- 円柱の点。 -/
theorem cyl_pt {K : Set E3} {ρ L : ℝ}
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K)
    {p q z : ℝ} (h : p ^ 2 + q ^ 2 ≤ ρ ^ 2) (hz : |z| ≤ L / 2) :
    (WithLp.toLp 2 ![p, q, z] : E3) ∈ K :=
  hcyl _ (by simpa using h) (by simpa using hz)

/-- 行 `(r₀, r₁, r₂)`（長さ 1）と、円柱の点 `−e(ρ r₀/m, ρ r₁/m, τ L/2)` の内積。 -/
theorem row_val {r0 r1 r2 ρ L e : ℝ} (hrow : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 = 1) :
    r0 * (-(e * (ρ * r0 / √(r0 ^ 2 + r1 ^ 2)))) + r1 * (-(e * (ρ * r1 / √(r0 ^ 2 + r1 ^ 2))))
      + r2 * (-(e * (sg r2 * (L / 2))))
      = -e * (ρ * √(1 - r2 ^ 2) + L / 2 * |r2|) := by
  have hm : √(1 - r2 ^ 2) = √(r0 ^ 2 + r1 ^ 2) := by congr 1; linarith
  rw [hm, ← sg_mul r2]
  set m := √(r0 ^ 2 + r1 ^ 2)
  have hnn : m * m = r0 ^ 2 + r1 ^ 2 := Real.mul_self_sqrt (by positivity)
  have hdiv : (r0 ^ 2 + r1 ^ 2) / m = m := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (r0 ^ 2 + r1 ^ 2) : 0 ≤ m) with h | h
    · change 0 = m at h
      rw [← h, div_zero]
    · rw [div_eq_iff h.ne', hnn]
  have e1 : r0 * (-(e * (ρ * r0 / m))) + r1 * (-(e * (ρ * r1 / m)))
      = -(e * ρ * ((r0 ^ 2 + r1 ^ 2) / m)) := by ring
  rw [e1, hdiv]
  ring

theorem row_mem {r0 r1 ρ : ℝ} (e : ℝ) (he : e ^ 2 = 1) :
    (-(e * (ρ * r0 / √(r0 ^ 2 + r1 ^ 2)))) ^ 2 + (-(e * (ρ * r1 / √(r0 ^ 2 + r1 ^ 2)))) ^ 2
      ≤ ρ ^ 2 := by
  set m := √(r0 ^ 2 + r1 ^ 2)
  have hnn : m ^ 2 = r0 ^ 2 + r1 ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (r0 ^ 2 + r1 ^ 2)) with h | h
  · change 0 = m at h
    rw [← h]
    simp only [div_zero, mul_zero, neg_zero]
    nlinarith [sq_nonneg ρ]
  · change 0 < m at h
    have e1 : (-(e * (ρ * r0 / m))) ^ 2 + (-(e * (ρ * r1 / m))) ^ 2
        = e ^ 2 * ρ ^ 2 * ((r0 ^ 2 + r1 ^ 2) / m ^ 2) := by
      simp only [neg_sq, mul_pow, div_pow]; ring
    rw [e1, he, ← hnn, div_self (by positivity), one_mul, mul_one]

/-- **側面の補題。** 駒 `K` が円柱 `{x₀² + x₁² ≤ ρ², |x₂| ≤ L/2}` を含み、`ρ ≤ L ≤ (1 + 1/√2)ρ`、`s < 2L` で
辺 `s` の立方体に入る置き方 `g` なら、`g⁻¹ 0` は軸から `ρ` 未満。 -/
theorem cyl_side {K : Set E3} {ρ L s : ℝ} (hρ : 0 < ρ) (hL1 : ρ ≤ L) (hL2 : L ≤ (1 + 1 / √2) * ρ)
    (hs0 : 0 ≤ s) (hs : s < 2 * L)
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K)
    (g : Motion) (hin : g '' K ⊆ s • cube) :
    g.symm 0 0 ^ 2 + g.symm 0 1 ^ 2 < ρ ^ 2 := by
  set y := g.symm 0
  set R := rotMat g
  set n := √(y 0 ^ 2 + y 1 ^ 2)
  have hnn : n * n = y 0 ^ 2 + y 1 ^ 2 := Real.mul_self_sqrt (by positivity)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)) with h0 | hn
  · change 0 = n at h0
    rw [← hnn, ← h0]; nlinarith
  change 0 < n at hn
  -- 列の直交
  have horth : ∀ k j, ∑ i, R i k * R i j = if k = j then 1 else 0 := fun k j => by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
      (rotMat_mem_orthogonal g)) k) j
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using h
  have o00 := horth 0 0
  have o11 := horth 1 1
  have o01 := horth 0 1
  have o20 := horth 2 0
  have o21 := horth 2 1
  have o22 := horth 2 2
  simp only [Fin.sum_univ_three, ite_true, ite_false, Fin.reduceEq] at o00 o11 o01 o20 o21 o22
  set β0 := y 0 / n
  set β1 := y 1 / n
  have hβ : β0 ^ 2 + β1 ^ 2 = 1 := by
    simp only [β0, β1, div_pow, ← add_div]
    rw [div_eq_one_iff_eq (by positivity)]
    nlinarith
  let β : Fin 3 → ℝ := ![β0, β1, 0]
  let b : Fin 3 → ℝ := fun i => ∑ k, R i k * β k
  have hb : ∀ i, b i = R i 0 * β0 + R i 1 * β1 := fun i => by
    simp [b, β, Fin.sum_univ_three]
  let v : Fin 3 → E3 := fun i => WithLp.toLp 2
    ![-(sg (b i) * (ρ * R i 0 / √(R i 0 ^ 2 + R i 1 ^ 2))),
      -(sg (b i) * (ρ * R i 1 / √(R i 0 ^ 2 + R i 1 ^ 2))),
      -(sg (b i) * (sg (R i 2) * (L / 2)))]
  have hv : ∀ i, v i ∈ K := fun i => by
    refine cyl_pt hcyl (row_mem _ (sg_sq _)) ?_
    rw [abs_neg, abs_mul, abs_mul]
    have h1 : |sg (b i)| = 1 := by rcases sg_pm (b i) with h | h <;> rw [h] <;> norm_num
    have h2 : |sg (R i 2)| = 1 := by rcases sg_pm (R i 2) with h | h <;> rw [h] <;> norm_num
    rw [h1, h2, abs_of_pos (by linarith)]; ring_nf; rfl
  have hfb := face_bound hs0 g hin β v hv
  have hrow : ∀ i, R i 0 ^ 2 + R i 1 ^ 2 + R i 2 ^ 2 = 1 := fun i => rotMat_row_sq g i
  have hterm : ∀ i, b i * ∑ j, R i j * v i j
      = -(|b i| * (ρ * √(1 - R i 2 ^ 2) + L / 2 * |R i 2|)) := fun i => by
    rw [Fin.sum_univ_three]
    change b i * (R i 0 * (-(sg (b i) * (ρ * R i 0 / √(R i 0 ^ 2 + R i 1 ^ 2))))
      + R i 1 * (-(sg (b i) * (ρ * R i 1 / √(R i 0 ^ 2 + R i 1 ^ 2))))
      + R i 2 * (-(sg (b i) * (sg (R i 2) * (L / 2))))) = _
    rw [row_val (hrow i), ← sg_mul (b i)]
    ring
  change ∑ k, β k * y k ≤ s / 2 * ∑ i, |b i| + ∑ i, b i * ∑ j, R i j * v i j at hfb
  rw [Finset.sum_congr rfl (fun i _ => hterm i)] at hfb
  simp only [Fin.sum_univ_three] at hfb
  have hlhs : β 0 * y 0 + β 1 * y 1 + β 2 * y 2 = n := by
    simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, β0, β1]
    field_simp
    linarith
  rw [hlhs] at hfb
  have hsb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
    rw [hb, hb, hb]
    linear_combination β0 ^ 2 * o00 + β1 ^ 2 * o11 + 2 * β0 * β1 * o01 + hβ
  have hab : R 0 2 * b 0 + R 1 2 * b 1 + R 2 2 * b 2 = 0 := by
    rw [hb, hb, hb]
    linear_combination β0 * o20 + β1 * o21
  have ha : R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 = 1 := rotMat_col_sq g 2
  have key := side_real hρ hL1 hL2 hs ha hsb hab
  have hlt : n < ρ := by linarith
  rw [← hnn]
  exact mul_self_lt_mul_self hn.le hlt |>.trans_le (le_of_eq (by ring))

/-! ## 4. 主定理 -/

/-- 開いた円柱の点は `K` の内部。 -/
theorem mem_interior_of_cyl {K : Set E3} {ρ L : ℝ}
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K) {y : E3}
    (h1 : y 0 ^ 2 + y 1 ^ 2 < ρ ^ 2) (h2 : |y 2| < L / 2) : y ∈ interior K := by
  have c1 : Continuous fun x : E3 => x 0 ^ 2 + x 1 ^ 2 := by fun_prop
  have c2 : Continuous fun x : E3 => |x 2| := by fun_prop
  have ho : IsOpen {x : E3 | x 0 ^ 2 + x 1 ^ 2 < ρ ^ 2 ∧ |x 2| < L / 2} :=
    (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
  exact mem_interior.2 ⟨{x : E3 | x 0 ^ 2 + x 1 ^ 2 < ρ ^ 2 ∧ |x 2| < L / 2},
    fun x hx => hcyl x hx.1.le hx.2.le, ho, ⟨h1, h2⟩⟩

/-- **主定理（m によらない下界）。** 駒 `K` が円柱 `{x₀² + x₁² ≤ ρ², |x₂| ≤ L/2}` を含み
`ρ ≤ L ≤ (1 + 1/√2)ρ` なら、辺 `s < 2L` の立方体に `K` は 2 個入らない（どの置き方の集まり `G` でも）。 -/
theorem cyl_not_fitsWith_two {K : Set E3} {ρ L s : ℝ} (hρ : 0 < ρ) (hL1 : ρ ≤ L)
    (hL2 : L ≤ (1 + 1 / √2) * ρ) (hs0 : 0 ≤ s) (hs : s < 2 * L)
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K) (G : Set Motion) :
    ¬ FitsWith G K cube 2 s := by
  have hL : 0 < L := by linarith
  have hdisc : ∀ a b τ : ℝ, a ^ 2 + b ^ 2 ≤ ρ ^ 2 → (τ = 1 ∨ τ = -1) →
      (WithLp.toLp 2 ![a, b, τ * (L / 2)] : E3) ∈ K := fun a b τ h hτ => by
    refine cyl_pt hcyl h ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < L / 2)]
    rcases hτ with rfl | rfl <;> norm_num
  refine not_fitsWith_two_of_centre fun g _ hin => zero_mem_interior_image g ?_
  refine mem_interior_of_cyl hcyl (cyl_side hρ hL1 hL2 hs0 hs hcyl g hin) (abs_lt.2 ⟨?_, ?_⟩)
  · have := cap_face_disc_k hρ.le hs0 hs hL2 hdisc g hin (-1) (Or.inr rfl)
    linarith
  · have := cap_face_disc_k hρ.le hs0 hs hL2 hdisc g hin 1 (Or.inl rfl)
    linarith

/-- 下界の形：2 個入る辺 `s ≥ 0` は `2L` 以上（鏡映込み）。 -/
theorem cyl_two_lower {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ) (hL1 : ρ ≤ L) (hL2 : L ≤ (1 + 1 / √2) * ρ)
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K) {s : ℝ} (hs0 : 0 ≤ s)
    (hf : FitsRefl K cube 2 s) : 2 * L ≤ s := by
  by_contra h
  exact cyl_not_fitsWith_two hρ hL1 hL2 hs0 (lt_of_not_ge h) hcyl _ hf

/-- 辺 `2L` で 2 個入れば、最小の辺はちょうど `2L`（回転だけ・鏡映込みの両方）。 -/
theorem cyl_isMinEdge {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ) (hL1 : ρ ≤ L) (hL2 : L ≤ (1 + 1 / √2) * ρ)
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K)
    (hfit : Fits K cube 2 (2 * L)) :
    IsMinEdge K cube 2 (2 * L) ∧ IsMinEdgeRefl K cube 2 (2 * L) := by
  have hL : 0 ≤ 2 * L := by linarith
  exact ⟨⟨⟨hL, hfit⟩, fun s hs => cyl_two_lower hρ hL1 hL2 hcyl hs.1 hs.2.fitsRefl⟩,
    ⟨⟨hL, hfit.fitsRefl⟩, fun s hs => cyl_two_lower hρ hL1 hL2 hcyl hs.1 hs.2⟩⟩

/-- `341/200 ≤ κ` なので、比の仮定は `L ≤ 1.705ρ` の形で渡してもよい。 -/
theorem le_kappa_mul {L ρ : ℝ} (hρ : 0 ≤ ρ) (h : L ≤ 341 / 200 * ρ) : L ≤ (1 + 1 / √2) * ρ :=
  le_trans h (mul_le_mul_of_nonneg_right k1705_le hρ)

/-! ## 5. 角柱と反角柱 -/

/-- 正 `m` 角柱は内接円の円柱を含む。 -/
theorem prism_cyl {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (x : E3) (h1 : x 0 ^ 2 + x 1 ^ 2 ≤ inr m ^ 2)
    (h2 : |x 2| ≤ L / 2) : x ∈ prism m L := by
  refine ⟨fun k => ?_, h2⟩
  set c := cos (2 * π * (k : ℕ) / m)
  set sn := sin (2 * π * (k : ℕ) / m)
  have hsc : sn ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  have hρ := (inr_pos hm).le
  have hsq : (c * x 0 + sn * x 1) ^ 2 ≤ inr m ^ 2 := by nlinarith [sq_nonneg (c * x 1 - sn * x 0)]
  nlinarith

/-- 正 `m` 反角柱は内接円の円柱（高さ `antiH m`）を含む。 -/
theorem antiprism_cyl {m : ℕ} (hm : 3 ≤ m) (x : E3) (h1 : x 0 ^ 2 + x 1 ^ 2 ≤ inr m ^ 2)
    (h2 : |x 2| ≤ antiH m / 2) : x ∈ antiprism m := by
  have hh := (antiH_pos hm).le
  have hρ0 := (inr_pos hm).le
  have hRρ : 0 ≤ circR m - inr m := by linarith [inr_le_circR hm]
  refine ⟨h2, fun j => ?_⟩
  set c := cos (π * ((j : ℕ) : ℝ) / m)
  set sn := sin (π * ((j : ℕ) : ℝ) / m)
  have hsc : sn ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  have hsq : (c * x 0 + sn * x 1) ^ 2 ≤ inr m ^ 2 := by nlinarith [sq_nonneg (c * x 1 - sn * x 0)]
  have hlin : c * x 0 + sn * x 1 ≤ inr m := by nlinarith
  have k1 : antiH m * (c * x 0 + sn * x 1) ≤ antiH m * inr m := mul_le_mul_of_nonneg_left hlin hh
  have k2 : (-1) ^ ((j : ℕ) + 1) * (circR m - inr m) * x 2 ≤ (circR m - inr m) * (antiH m / 2) := by
    have e : (-1 : ℝ) ^ ((j : ℕ) + 1) * (circR m - inr m) * x 2
        = (circR m - inr m) * ((-1) ^ ((j : ℕ) + 1) * x 2) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) ?_) hRρ
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h2
  linarith

/-- **正 `m` 角柱（m によらない）。** `inr m ≤ L ≤ (1 + 1/√2)inr m` なら、辺 `s < 2L` の立方体に 2 個入らない
（鏡映込み）。 -/
theorem prism_two_lower {m : ℕ} (hm : 3 ≤ m) {L s : ℝ} (h1 : inr m ≤ L) (h2 : L ≤ (1 + 1 / √2) * inr m)
    (hs0 : 0 ≤ s) (hs : s < 2 * L) : ¬ FitsRefl (prism m L) cube 2 s :=
  cyl_not_fitsWith_two (inr_pos hm) h1 h2 hs0 hs (prism_cyl hm) _

/-- **正 `m` 反角柱（m によらない）。** `inr m ≤ antiH m ≤ (1 + 1/√2)inr m` なら、辺 `s < 2h` の立方体に
2 個入らない（鏡映込み）。 -/
theorem antiprism_two_lower {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (h1 : inr m ≤ antiH m)
    (h2 : antiH m ≤ (1 + 1 / √2) * inr m) (hs0 : 0 ≤ s) (hs : s < 2 * antiH m) :
    ¬ FitsRefl (antiprism m) cube 2 s :=
  cyl_not_fitsWith_two (inr_pos hm) h1 h2 hs0 hs (antiprism_cyl hm) _

/-- **等号（`m = 4j`）。** `inr m ≤ L ≤ (1 + 1/√2)inr m` の正 `4j` 角柱 2 個の最小の辺は `2L`
（回転だけ・鏡映込みの両方）。 -/
theorem prism_four_mul_isMinEdge {j : ℕ} (hj : 0 < j) {L : ℝ} (h1 : inr (4 * j) ≤ L)
    (h2 : L ≤ (1 + 1 / √2) * inr (4 * j)) :
    IsMinEdge (prism (4 * j) L) cube 2 (2 * L) ∧ IsMinEdgeRefl (prism (4 * j) L) cube 2 (2 * L) :=
  cyl_isMinEdge (inr_pos (by omega)) h1 h2 (prism_cyl (by omega)) (prism_fits_two_stack hj h1)

end

end PackLean.TS1
