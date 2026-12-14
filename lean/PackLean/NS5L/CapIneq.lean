import Mathlib

/-!
# NS5L 段 0 の試作：ふた（角柱の上下の面）の補題の核の不等式（2026-12-02）

単位ベクトル `a`（角柱の軸を回したもの）について、`Aᵢ = |aᵢ|`、`Uᵢ = √(1 − Aᵢ²)` と置くと

  `17/10 · (A₀ + A₁ + A₂ − 1) ≤ Σᵢ Aᵢ Uᵢ`。

本家（platonic-packing の lean-optimality、`PolyPrism.pcap`）は同じ形を定数 `7/10 · (S + 1)`（`L ≤ 7/5 ρ`）で
使っている。定数の下限は `1 + 1/√2 ≈ 1.7071`（軸の近く、`a ≈ (1, ε, ε)` で近づく）なので、`17/10` はほぼ
最良。これで「ふたの面は `s < 2L` なら中心を内側に置く」が `L ≤ 17/10 · ρ`（ρ は底の多角形の内接円の半径）
の角柱で成り立つ：pr5（L/ρ ≈ 1.453）・pr8l15（1.243）・pr8l2（1.657）・pr12l3（1.608）。pr6l15（1.732）は外。

証明：最大の成分を `x` とする（`x ≥ y, z`）。`Uᵢ² = Aⱼ² + Aₖ²` から `U ≥ 7/10 (y + z)`・`V ≥ x`・`W ≥ x` など。
* `y + z ≤ 1`：`Σ ≥ 17/10 · x (y + z)`、差は `17/10 (1 − x)(1 − y − z) ≥ 0`。
* `y + z > 1`：`Σ ≥ 7/10 · 2(xy + yz + zx) = 7/10 (S² − 1)`、`S > 3/2` なので `≥ 17/10 (S − 1)`。
-/

namespace PackLean.NS5L

/-- 最大の成分が `x` のとき（`U, V, W` は `√(1−x²), √(1−y²), √(1−z²)` の性質だけを使う）。 -/
theorem cap_core {x y z U V W : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : y ≤ x) (hxz : z ≤ x) (h1 : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hU : 7 / 10 * (y + z) ≤ U) (hV : x ≤ V) (hW : x ≤ W)
    (hV2 : 7 / 10 * (x + z) ≤ V) (hW2 : 7 / 10 * (x + y) ≤ W) :
    17 / 10 * (x + y + z - 1) ≤ x * U + y * V + z * W := by
  have hx1 : x ≤ 1 := by nlinarith
  have aU := mul_le_mul_of_nonneg_left hU hx
  have aV := mul_le_mul_of_nonneg_left hV hy
  have aW := mul_le_mul_of_nonneg_left hW hz
  rcases le_or_gt (y + z) 1 with hs | hs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hs)]
  · have aV2 := mul_le_mul_of_nonneg_left hV2 hy
    have aW2 := mul_le_mul_of_nonneg_left hW2 hz
    have hS : 3 / 2 < x + y + z := by linarith
    have hS2 : (x + y + z) ^ 2 = 1 + 2 * (x * y + y * z + z * x) := by nlinarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ x + y + z - 1 by linarith)
      (show (0 : ℝ) ≤ 7 / 10 * (x + y + z) - 1 by linarith)]

/-- `√(1 − a²)` の下からの見積り（`b² + c² = 1 − a²`、`b, c ≥ 0`）。 -/
theorem sqrt_facts {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    b ≤ Real.sqrt (1 - a ^ 2) ∧ c ≤ Real.sqrt (1 - a ^ 2) ∧
      7 / 10 * (b + c) ≤ Real.sqrt (1 - a ^ 2) := by
  have e : 1 - a ^ 2 = b ^ 2 + c ^ 2 := by linarith
  rw [e]
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.le_sqrt_of_sq_le (by nlinarith),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (b - c)])⟩

/-- **ふたの補題の核**：単位ベクトル `a` について `17/10 (Σ|aᵢ| − 1) ≤ Σ |aᵢ| √(1 − aᵢ²)`。 -/
theorem cap_ineq (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) :
    17 / 10 * (|a0| + |a1| + |a2| - 1) ≤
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
  obtain ⟨u1, u2, u3⟩ := sqrt_facts (a := x) hy hz h'
  obtain ⟨v1, v2, v3⟩ := sqrt_facts (a := y) hx hz (by linarith)
  obtain ⟨w1, w2, w3⟩ := sqrt_facts (a := z) hx hy (by linarith)
  -- `x`・`y`・`z` のどれが最大かで分ける
  rcases le_total y x with hxy | hxy <;> rcases le_total z x with hxz | hxz <;>
    rcases le_total z y with hyz | hyz
  all_goals first
    | exact cap_core hx hy hz hxy hxz h' u3 v1 w1 (by linarith) (by linarith)
    | (have := cap_core hy hx hz (by linarith) (by linarith) (by linarith) v3 u1 w2
          (by linarith) (by linarith)
       linarith)
    | (have := cap_core hz hx hy (by linarith) (by linarith) (by linarith) w3 u2 v2
          (by linarith) (by linarith)
       linarith)

#print axioms cap_ineq

end PackLean.NS5L
