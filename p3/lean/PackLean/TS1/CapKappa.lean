import Mathlib

/-!
# TS1e 段 1 (1)：ふたの補題の核の不等式を最良の定数 `1 + 1/√2` で（2026-12-07）

単位ベクトル `a` について、`Aᵢ = |aᵢ|` と置くと

  `(1 + 1/√2) · (A₀ + A₁ + A₂ − 1) ≤ Σᵢ Aᵢ √(1 − Aᵢ²)`。

`NS5L/CapIneq.lean` の `cap_ineq`（定数 `17/10`）と同じ示し方で、`7/10` を `c = 1/√2` に、`17/10` を
`1 + c` に替えただけ（`7/10` は `1/√2` を下から丸めた数だった）。`a = (√(1 − 2t²), t, t)`、`t → 0` で
差は `κ t²` の大きさになるので、定数 `κ = 1 + 1/√2` は最良（設計 `plan/TS1_theory_map.md` 17.3）。

証明：最大の成分を `x` とする。`√(1 − x²) = √(y² + z²) ≥ c (y + z)`、`√(1 − y²) ≥ x` と `≥ c (x + z)` など。
* `y + z ≤ 1`：`Σ ≥ (1 + c) x (y + z)`、差は `(1 + c)(1 − x)(1 − y − z) ≥ 0`。
* `y + z > 1`：`Σ ≥ c · 2(xy + yz + zx) = c (S² − 1)`、差は `(S − 1)(c S − 1) ≥ 0`（`S > 3/2`、`c ≥ 7/10`）。
-/

namespace PackLean.TS1

/-- 最大の成分が `x` のとき（`c` は `2c² = 1` の正の数、`U, V, W` は `√` の性質だけを使う）。 -/
theorem capK_core {c x y z U V W : ℝ} (hc0 : 0 ≤ c) (hc2 : 2 * c ^ 2 = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : y ≤ x) (hxz : z ≤ x) (h1 : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hU : c * (y + z) ≤ U) (hV : x ≤ V) (hW : x ≤ W)
    (hV2 : c * (x + z) ≤ V) (hW2 : c * (x + y) ≤ W) :
    (1 + c) * (x + y + z - 1) ≤ x * U + y * V + z * W := by
  have hx1 : x ≤ 1 := by nlinarith
  have hc7 : 7 / 10 ≤ c := by nlinarith
  have aU := mul_le_mul_of_nonneg_left hU hx
  have aV := mul_le_mul_of_nonneg_left hV hy
  have aW := mul_le_mul_of_nonneg_left hW hz
  rcases le_or_gt (y + z) 1 with hs | hs
  · have k := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 + c by linarith) (sub_nonneg.mpr hx1))
      (sub_nonneg.mpr hs)
    nlinarith
  · have aV2 := mul_le_mul_of_nonneg_left hV2 hy
    have aW2 := mul_le_mul_of_nonneg_left hW2 hz
    have hS : 3 / 2 < x + y + z := by linarith
    have hS2 : (x + y + z) ^ 2 = 1 + 2 * (x * y + y * z + z * x) := by nlinarith
    have hcS : 1 ≤ c * (x + y + z) := by nlinarith
    have k := mul_nonneg (show (0 : ℝ) ≤ x + y + z - 1 by linarith) (sub_nonneg.mpr hcS)
    nlinarith

/-- `√(1 − a²)` の下からの見積り（`b² + d² = 1 − a²`、`b, d ≥ 0`、`2c² = 1`）。 -/
theorem sqrtK_facts {c a b d : ℝ} (hc0 : 0 ≤ c) (hc2 : 2 * c ^ 2 = 1) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    b ≤ Real.sqrt (1 - a ^ 2) ∧ d ≤ Real.sqrt (1 - a ^ 2) ∧
      c * (b + d) ≤ Real.sqrt (1 - a ^ 2) := by
  have e : 1 - a ^ 2 = b ^ 2 + d ^ 2 := by linarith
  have hc2' : c ^ 2 = 1 / 2 := by linarith
  rw [e]
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.le_sqrt_of_sq_le (by nlinarith),
    Real.le_sqrt_of_sq_le ?_⟩
  rw [mul_pow, hc2']
  nlinarith [sq_nonneg (b - d)]

/-- `2c² = 1` の正の数 `c` での形。 -/
theorem capK_ineq_c {c : ℝ} (hc0 : 0 ≤ c) (hc2 : 2 * c ^ 2 = 1) (a0 a1 a2 : ℝ)
    (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) :
    (1 + c) * (|a0| + |a1| + |a2| - 1) ≤
      |a0| * Real.sqrt (1 - a0 ^ 2) + |a1| * Real.sqrt (1 - a1 ^ 2) +
        |a2| * Real.sqrt (1 - a2 ^ 2) := by
  set x := |a0| with hxd
  set y := |a1| with hyd
  set z := |a2| with hzd
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hz : 0 ≤ z := abs_nonneg _
  have h' : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by simp only [hxd, hyd, hzd, sq_abs]; exact h
  have e0 : a0 ^ 2 = x ^ 2 := (sq_abs a0).symm
  have e1 : a1 ^ 2 = y ^ 2 := (sq_abs a1).symm
  have e2 : a2 ^ 2 = z ^ 2 := (sq_abs a2).symm
  rw [e0, e1, e2]
  obtain ⟨u1, u2, u3⟩ := sqrtK_facts (a := x) hc0 hc2 hy hz h'
  obtain ⟨v1, v2, v3⟩ := sqrtK_facts (a := y) hc0 hc2 hx hz (by linarith)
  obtain ⟨w1, w2, w3⟩ := sqrtK_facts (a := z) hc0 hc2 hx hy (by linarith)
  -- `x`・`y`・`z` のどれが最大かで分ける
  rcases le_total y x with hxy | hxy <;> rcases le_total z x with hxz | hxz <;>
    rcases le_total z y with hyz | hyz
  all_goals first
    | exact capK_core hc0 hc2 hx hy hz hxy hxz h' u3 v1 w1 (by linarith) (by linarith)
    | (have := capK_core hc0 hc2 hy hx hz (by linarith) (by linarith) (by linarith) v3 u1 w2
          (by linarith) (by linarith)
       linarith)
    | (have := capK_core hc0 hc2 hz hx hy (by linarith) (by linarith) (by linarith) w3 u2 v2
          (by linarith) (by linarith)
       linarith)

/-- `c = 1/√2` は `2c² = 1`。 -/
theorem inv_sqrt_two_sq : 2 * (1 / Real.sqrt 2) ^ 2 = 1 := by
  rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **ふたの補題の核（最良の定数）**：単位ベクトル `a` について
`(1 + 1/√2)(Σ|aᵢ| − 1) ≤ Σ |aᵢ| √(1 − aᵢ²)`。 -/
theorem capK_ineq (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) :
    (1 + 1 / Real.sqrt 2) * (|a0| + |a1| + |a2| - 1) ≤
      |a0| * Real.sqrt (1 - a0 ^ 2) + |a1| * Real.sqrt (1 - a1 ^ 2) +
        |a2| * Real.sqrt (1 - a2 ^ 2) :=
  capK_ineq_c (by positivity) inv_sqrt_two_sq a0 a1 a2 h

/-- `1 + 1/√2` 以下のどの定数 `k` でも（`Σ|aᵢ| ≥ 1` なので）。`k = 17/10` が `NS5L.cap_ineq`。 -/
theorem capK_ineq_le {k : ℝ} (hk : k ≤ 1 + 1 / Real.sqrt 2) (a0 a1 a2 : ℝ)
    (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) :
    k * (|a0| + |a1| + |a2| - 1) ≤
      |a0| * Real.sqrt (1 - a0 ^ 2) + |a1| * Real.sqrt (1 - a1 ^ 2) +
        |a2| * Real.sqrt (1 - a2 ^ 2) := by
  have hS : 0 ≤ |a0| + |a1| + |a2| - 1 := by
    have h0 := abs_nonneg a0
    have h1 := abs_nonneg a1
    have h2 := abs_nonneg a2
    have e : |a0| ^ 2 + |a1| ^ 2 + |a2| ^ 2 = 1 := by simp only [sq_abs]; exact h
    nlinarith [mul_nonneg h0 h1, mul_nonneg h1 h2, mul_nonneg h0 h2]
  exact le_trans (mul_le_mul_of_nonneg_right hk hS) (capK_ineq a0 a1 a2 h)

#print axioms capK_ineq
#print axioms capK_ineq_le

end PackLean.TS1
