import Mathlib
import PackLean.NS5L.Orbit

/-!
# NS5Lp6：正六角柱（pr6l15）のふたの補題の部品（2026-12-04、設計 `plan/NS5L_design.md` 17 節）

17.4 節の順の最初の部分：

* `cap_ineq_far`（遠方の核）：単位ベクトル `a` で、どの成分も `aᵢ² ≤ 24/25` なら
  `1733/1000 · (Σ|aᵢ| − 1) ≤ Σ |aᵢ| √(1 − aᵢ²)`。`CapIneq.cap_ineq`（定数 17/10）と同じ作り。
* 六角形（外接円の半径 1、頂点は 30°・90°・…）の支持の値 `hexH p₀ p₁ = max |p₁| (√3/2 |p₀| + |p₁|/2)` と、
  その事実 `hexH_nonneg`・`hexH_ge`・`hexH_le`・`hexH_smul`・`hexH_add`・`hexH_perp`、頂点で届くこと `hexH_attain`
  （頂点は `IsHexVert` の 6 点、`prism 6 L` に入ることは `hexVert_mem`、`inr6 : inr 6 = √3/2`）。
* 行の直交 `rotMat_row_dot`（i ≠ j で `Σₖ Rᵢₖ Rⱼₖ = 0`、`Centre.rotMat_row_sq` と同じ取り方）。
* `hex_pair`（ほぼ直交する 2 行、17.4 (c)）と `tube_core`（管の補題の核、17.4 (d)、3 次の損は粗く 3.49 u³）。
* 組み立て（17.4 (e)、17.9 の指摘 3 の形）：`hex_near`（軸の近く）・`cap_hex_real`（数の部分、遠方と軸の近くに
  分ける）・`cap_face_hex`（ふたの補題、3 軸とも頂点で `face_bound` 1 回）・`prism6_not_fitsRefl_two_of_side0`
  （`Orbit` の同名の定理の写しで、ふたを `cap_face_hex` に替えたもの。`side_of_side0` を使うため import は `Orbit`）。

ほかのファイル（`Centre`・`CapIneq`・`Orbit`・`Spec`・`TypeM`）は直さない。
-/

namespace PackLean.NS5L

open Real

/-! ## 1. 遠方の核 -/

/-- 最大の成分が `x`（`x² ≤ 24/25`）のとき。`U, V, W` は `√(1−x²), √(1−y²), √(1−z²)` の性質だけを使う。 -/
theorem far_core {x y z U V W : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : y ≤ x) (hxz : z ≤ x) (h1 : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hb : x ^ 2 ≤ 24 / 25)
    (hU : 7 / 10 * (y + z) ≤ U) (hV : x ≤ V) (hW : x ≤ W)
    (hV2 : 7 / 10 * (x + z) ≤ V) (hW2 : 7 / 10 * (x + y) ≤ W) :
    1733 / 1000 * (x + y + z - 1) ≤ x * U + y * V + z * W := by
  have hx1 : x ≤ 1 := by nlinarith
  have aU := mul_le_mul_of_nonneg_left hU hx
  have aV := mul_le_mul_of_nonneg_left hV hy
  have aW := mul_le_mul_of_nonneg_left hW hz
  -- w = 1 − x：w (1 + x) = y² + z²
  have hq : y ^ 2 + z ^ 2 ≥ 1 / 25 := by linarith
  have hw : (1 - x) * (1 + x) = y ^ 2 + z ^ 2 := by linear_combination -h1
  have hw2 : (1 - x) * 2 ≥ y ^ 2 + z ^ 2 := by nlinarith
  have ht2 : y ^ 2 + z ^ 2 ≥ (y + z) ^ 2 / 2 := by nlinarith [sq_nonneg (y - z)]
  rcases le_or_gt (y + z) (9 / 10) with ht | ht
  · -- Σ ≥ 17/10 · x t、差は w (1.733 − 1.7 t) − 0.033 t
    have hmain : 1733 / 1000 * (x + (y + z) - 1) ≤ 17 / 10 * x * (y + z) := by
      have hc : 0 ≤ 1733 / 1000 - 17 / 10 * (y + z) := by linarith
      rcases le_or_gt (y + z) (3 / 10) with ht3 | ht3
      · have hw1 : 1 - x ≥ 1 / 50 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hw1 hc]
      · have hw1 : 1 - x ≥ (y + z) ^ 2 / 4 := by linarith
        have hk := mul_le_mul_of_nonneg_right hw1 hc
        -- t (1.733 − 1.7 t) ≥ 0.132（3/10 ≤ t ≤ 9/10）
        have hp : (y + z) * (1733 / 1000 - 17 / 10 * (y + z)) ≥ 132 / 1000 := by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ y + z - 3 / 10 by linarith)
            (show (0 : ℝ) ≤ 9 / 10 - (y + z) by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ y + z by linarith)]
    nlinarith
  · -- Σ ≥ 7/10 (S² − 1)、S ≥ 3/2
    have aV2 := mul_le_mul_of_nonneg_left hV2 hy
    have aW2 := mul_le_mul_of_nonneg_left hW2 hz
    have hxS : x * (x + y + z) ≥ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hxy hy, mul_le_mul_of_nonneg_left hxz hz]
    have hS : 3 / 2 ≤ x + y + z := by
      by_contra hc
      rw [not_le] at hc
      have : x < 3 / 5 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hc.le hx]
    have hS2 : (x + y + z) ^ 2 = 1 + 2 * (x * y + y * z + z * x) := by nlinarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ x + y + z - 1 by linarith)
      (show (0 : ℝ) ≤ 7 / 10 * (x + y + z) - 1733 / 1000 + 7 / 10 by linarith)]

/-- **遠方の核**：単位ベクトル `a` で、どの成分も `aᵢ² ≤ 24/25` なら
`1733/1000 (Σ|aᵢ| − 1) ≤ Σ |aᵢ| √(1 − aᵢ²)`。 -/
theorem cap_ineq_far (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1)
    (h0 : a0 ^ 2 ≤ 24 / 25) (h1 : a1 ^ 2 ≤ 24 / 25) (h2 : a2 ^ 2 ≤ 24 / 25) :
    1733 / 1000 * (|a0| + |a1| + |a2| - 1) ≤
      |a0| * √(1 - a0 ^ 2) + |a1| * √(1 - a1 ^ 2) + |a2| * √(1 - a2 ^ 2) := by
  set x := |a0| with hxd
  set y := |a1| with hyd
  set z := |a2| with hzd
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hz : 0 ≤ z := abs_nonneg _
  have e0 : a0 ^ 2 = x ^ 2 := (sq_abs a0).symm
  have e1 : a1 ^ 2 = y ^ 2 := (sq_abs a1).symm
  have e2 : a2 ^ 2 = z ^ 2 := (sq_abs a2).symm
  have h' : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by rw [← e0, ← e1, ← e2]; exact h
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
  rw [e0, e1, e2]
  obtain ⟨u1, u2, u3⟩ := sqrt_facts' (a := x) hy hz h'
  obtain ⟨v1, v2, v3⟩ := sqrt_facts' (a := y) hx hz (by linarith)
  obtain ⟨w1, w2, w3⟩ := sqrt_facts' (a := z) hx hy (by linarith)
  rcases le_total y x with hxy | hxy <;> rcases le_total z x with hxz | hxz <;>
    rcases le_total z y with hyz | hyz
  all_goals first
    | exact far_core hx hy hz hxy hxz h' h0 u3 v1 w1 (by linarith) (by linarith)
    | (have := far_core hy hx hz (by linarith) (by linarith) (by linarith) h1 v3 u1 w2
          (by linarith) (by linarith)
       linarith)
    | (have := far_core hz hx hy (by linarith) (by linarith) (by linarith) h2 w3 u2 v2
          (by linarith) (by linarith)
       linarith)
where
  /-- `√(1 − a²)` の下からの見積り（`CapIneq.sqrt_facts` と同じ、import を増やさないための写し）。 -/
  sqrt_facts' {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
      b ≤ √(1 - a ^ 2) ∧ c ≤ √(1 - a ^ 2) ∧ 7 / 10 * (b + c) ≤ √(1 - a ^ 2) := by
    have e : 1 - a ^ 2 = b ^ 2 + c ^ 2 := by linarith
    rw [e]
    exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.le_sqrt_of_sq_le (by nlinarith),
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (b - c)])⟩

/-! ## 2. 六角形の支持の値 -/

/-- 外接円の半径 1・頂点が 30°・90°・150°・… の正六角形（`prism 6` の底）の支持の値。 -/
noncomputable def hexH (p0 p1 : ℝ) : ℝ := max |p1| (√3 / 2 * |p0| + |p1| / 2)

theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- `0 ≤ b`、`a² ≤ b²` なら `a ≤ b`。 -/
theorem le_of_sq_le_sq'' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_le_mul_of_nonneg_left hc.le hb]

/-- 六角形の 6 頂点 `(0, ±1)`・`(±√3/2, ±1/2)`（`prism_vertex_mem` の `(2j+1)π/6`、半径 `circR 6 = 1`。
向きは 17.9 節の機械の検査で確かめた）。 -/
def IsHexVert (w0 w1 : ℝ) : Prop :=
  (w0 = 0 ∧ (w1 = 1 ∨ w1 = -1)) ∨ ((w0 = √3 / 2 ∨ w0 = -(√3 / 2)) ∧ (w1 = 1 / 2 ∨ w1 = -(1 / 2)))

theorem IsHexVert.neg {w0 w1 : ℝ} (h : IsHexVert w0 w1) : IsHexVert (-w0) (-w1) := by
  rcases h with ⟨h0, h1 | h1⟩ | ⟨h0 | h0, h1 | h1⟩ <;> subst h0 <;> subst h1 <;>
    simp [IsHexVert]

/-- 支持の値は頂点で届く：`p·w = hexH p` の頂点 `w` がある。 -/
theorem hexH_attain_max (p0 p1 : ℝ) : ∃ w0 w1, IsHexVert w0 w1 ∧ p0 * w0 + p1 * w1 = hexH p0 p1 := by
  unfold hexH
  rcases le_total (√3 / 2 * |p0| + |p1| / 2) |p1| with h | h
  · rw [max_eq_left h]
    rcases abs_cases p1 with ⟨e, _⟩ | ⟨e, _⟩
    · exact ⟨0, 1, Or.inl ⟨rfl, Or.inl rfl⟩, by rw [e]; ring⟩
    · exact ⟨0, -1, Or.inl ⟨rfl, Or.inr rfl⟩, by rw [e]; ring⟩
  · rw [max_eq_right h]
    rcases abs_cases p0 with ⟨e0, _⟩ | ⟨e0, _⟩ <;> rcases abs_cases p1 with ⟨e1, _⟩ | ⟨e1, _⟩
    · exact ⟨√3 / 2, 1 / 2, Or.inr ⟨Or.inl rfl, Or.inl rfl⟩, by rw [e0, e1]; ring⟩
    · exact ⟨√3 / 2, -(1 / 2), Or.inr ⟨Or.inl rfl, Or.inr rfl⟩, by rw [e0, e1]; ring⟩
    · exact ⟨-(√3 / 2), 1 / 2, Or.inr ⟨Or.inr rfl, Or.inl rfl⟩, by rw [e0, e1]; ring⟩
    · exact ⟨-(√3 / 2), -(1 / 2), Or.inr ⟨Or.inr rfl, Or.inr rfl⟩, by rw [e0, e1]; ring⟩

/-- **`hexH_attain`**：符号 `ε = ±1` について、頂点 `w` で `ε (p·w) = −hexH p`。 -/
theorem hexH_attain (p0 p1 ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∃ w0 w1, IsHexVert w0 w1 ∧ ε * (p0 * w0 + p1 * w1) = -hexH p0 p1 := by
  obtain ⟨w0, w1, hw, he⟩ := hexH_attain_max p0 p1
  rcases hε with rfl | rfl
  · exact ⟨-w0, -w1, hw.neg, by rw [← he]; ring⟩
  · exact ⟨w0, w1, hw, by rw [← he]; ring⟩

theorem hexH_nonneg (p0 p1 : ℝ) : 0 ≤ hexH p0 p1 :=
  le_trans (abs_nonneg p1) (le_max_left _ _)

theorem hexH_ge (p0 p1 : ℝ) : √3 / 2 * √(p0 ^ 2 + p1 ^ 2) ≤ hexH p0 p1 := by
  set r := √3 with hrd
  have hr : r ^ 2 = 3 := sqrt3_sq
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set C := |p0|
  set S := |p1|
  have hC : 0 ≤ C := abs_nonneg _
  have hS : 0 ≤ S := abs_nonneg _
  have hn0 : 0 ≤ √(p0 ^ 2 + p1 ^ 2) := Real.sqrt_nonneg _
  have hn : √(p0 ^ 2 + p1 ^ 2) ^ 2 = C ^ 2 + S ^ 2 := by
    rw [Real.sq_sqrt (by positivity), sq_abs, sq_abs]
  have hL : (r / 2 * √(p0 ^ 2 + p1 ^ 2)) ^ 2 = r ^ 2 / 4 * (C ^ 2 + S ^ 2) := by
    rw [mul_pow, hn]; ring
  unfold hexH
  rcases le_total S (r * C) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    refine le_of_sq_le_sq'' (by positivity) ?_
    have e : (r / 2 * C + S / 2) ^ 2 - r ^ 2 / 4 * (C ^ 2 + S ^ 2) = S * (r * C - S) / 2 := by
      linear_combination (-S ^ 2 / 4) * hr
    nlinarith [mul_nonneg hS (sub_nonneg.2 h)]
  · refine le_trans ?_ (le_max_left _ _)
    refine le_of_sq_le_sq'' hS ?_
    have : (r * C) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    rw [hL]
    nlinarith

theorem hexH_le (p0 p1 : ℝ) : hexH p0 p1 ≤ √(p0 ^ 2 + p1 ^ 2) := by
  set r := √3 with hrd
  have hr : r ^ 2 = 3 := sqrt3_sq
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hn0 : 0 ≤ √(p0 ^ 2 + p1 ^ 2) := Real.sqrt_nonneg _
  have hn : √(p0 ^ 2 + p1 ^ 2) ^ 2 = |p0| ^ 2 + |p1| ^ 2 := by
    rw [Real.sq_sqrt (by positivity), sq_abs, sq_abs]
  unfold hexH
  refine max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg p0])) ?_
  refine le_of_sq_le_sq'' hn0 ?_
  have e : (|p0| ^ 2 + |p1| ^ 2) - (r / 2 * |p0| + |p1| / 2) ^ 2 = (|p0| / 2 - r / 2 * |p1|) ^ 2 := by
    linear_combination (-|p0| ^ 2 / 4 - |p1| ^ 2 / 4) * hr
  nlinarith [sq_nonneg (|p0| / 2 - r / 2 * |p1|)]

/-- 正の倍：`hexH (c p) = |c| hexH p`（17.9 節の指摘 1）。 -/
theorem hexH_smul (c p0 p1 : ℝ) : hexH (c * p0) (c * p1) = |c| * hexH p0 p1 := by
  unfold hexH
  rw [abs_mul, abs_mul,
    show √3 / 2 * (|c| * |p0|) + |c| * |p1| / 2 = |c| * (√3 / 2 * |p0| + |p1| / 2) by ring]
  exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm

/-- 和：`hexH (a + b) ≤ hexH a + hexH b`。 -/
theorem hexH_add (a0 a1 b0 b1 : ℝ) : hexH (a0 + b0) (a1 + b1) ≤ hexH a0 a1 + hexH b0 b1 := by
  have hρ : 0 ≤ √3 / 2 := by positivity
  have ha := le_max_left |a1| (√3 / 2 * |a0| + |a1| / 2)
  have ha' := le_max_right |a1| (√3 / 2 * |a0| + |a1| / 2)
  have hb := le_max_left |b1| (√3 / 2 * |b0| + |b1| / 2)
  have hb' := le_max_right |b1| (√3 / 2 * |b0| + |b1| / 2)
  have pa := mul_le_mul_of_nonneg_left (le_abs_self a0) hρ
  have pa' := mul_le_mul_of_nonneg_left (neg_le_abs a0) hρ
  have pb := mul_le_mul_of_nonneg_left (le_abs_self b0) hρ
  have pb' := mul_le_mul_of_nonneg_left (neg_le_abs b0) hρ
  have qa := le_abs_self a1
  have qa' := neg_le_abs a1
  have qb := le_abs_self b1
  have qb' := neg_le_abs b1
  unfold hexH at *
  refine max_le ?_ ?_
  · rcases abs_cases (a1 + b1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  · rcases abs_cases (a0 + b0) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (a1 + b1) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> nlinarith

/-- **直交する 2 方向の和**：`(1 + √3/2) |p| ≤ hexH p + hexH p⊥`（`p⊥ = (−p₁, p₀)`）。 -/
theorem hexH_perp (p0 p1 : ℝ) :
    (1 + √3 / 2) * √(p0 ^ 2 + p1 ^ 2) ≤ hexH p0 p1 + hexH (-p1) p0 := by
  set r := √3 with hrd
  have hr : r ^ 2 = 3 := sqrt3_sq
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set C := |p0| with hCd
  set S := |p1| with hSd
  have hC : 0 ≤ C := abs_nonneg _
  have hS : 0 ≤ S := abs_nonneg _
  have hn : √(p0 ^ 2 + p1 ^ 2) ^ 2 = C ^ 2 + S ^ 2 := by
    rw [Real.sq_sqrt (by positivity), sq_abs, sq_abs]
  have hL : ((1 + r / 2) * √(p0 ^ 2 + p1 ^ 2)) ^ 2 = (1 + r / 2) ^ 2 * (C ^ 2 + S ^ 2) := by
    rw [mul_pow, hn]
  have hP : hexH (-p1) p0 = max C (r / 2 * S + C / 2) := by
    unfold hexH; rw [abs_neg]
  have hQ : hexH p0 p1 = max S (r / 2 * C + S / 2) := rfl
  rw [hP, hQ]
  rcases le_total (r * S) C with h1 | h1
  · -- 扇 1：hexH p ≥ ρC + S/2、hexH p⊥ ≥ C
    refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_left _ _))
    refine le_of_sq_le_sq'' (by positivity) ?_
    have e : (r / 2 * C + S / 2 + C) ^ 2 - (1 + r / 2) ^ 2 * (C ^ 2 + S ^ 2)
        = (1 + r / 2) * S * (C - r * S) := by
      linear_combination (S ^ 2 / 4) * hr
    rw [hL]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 + r / 2 by positivity) hS) (sub_nonneg.2 h1)]
  rcases le_total (r * C) S with h2 | h2
  · -- 扇 3：hexH p ≥ S、hexH p⊥ ≥ ρS + C/2
    refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_right _ _))
    refine le_of_sq_le_sq'' (by positivity) ?_
    have e : (S + (r / 2 * S + C / 2)) ^ 2 - (1 + r / 2) ^ 2 * (C ^ 2 + S ^ 2)
        = (1 + r / 2) * C * (S - r * C) := by
      linear_combination (C ^ 2 / 4) * hr
    rw [hL]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 + r / 2 by positivity) hC) (sub_nonneg.2 h2)]
  · -- 間の扇：両方とも 2 つ目の項
    refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
    refine le_of_sq_le_sq'' (by positivity) ?_
    have e : (r / 2 * C + S / 2 + (r / 2 * S + C / 2)) ^ 2 - (1 + r / 2) ^ 2 * (C ^ 2 + S ^ 2)
        = (2 + r) / 4 * (r * S - C) * (r * C - S) := by
      linear_combination (C ^ 2 / 4 - C * S * r / 4 + S ^ 2 / 4) * hr
    rw [hL]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ (2 + r) / 4 by positivity)
      (sub_nonneg.2 h1)) (sub_nonneg.2 h2)]

/-! ## 3. ほぼ直交する 2 行 -/

/-- **`hex_pair`**：置き方の行列の 2 行の水平の部分 `p`・`q`（`|p|² = 1 − y²`、`|q|² = 1 − z²`、
`(p·q)² = y² z²`、`x² = 1 − y² − z²`）について
`y hexH p + z hexH q ≥ x |p| (ρ(y + z) + (1 − ρ) min(y, z)) − y z²`（ρ = √3/2）。
筋は 17.4 (c)、`hexH q ≥ x hexH p⊥ − yz` は 17.9 の指摘 2 の短い形。 -/
theorem hex_pair {p0 p1 q0 q1 x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx2 : x ^ 2 = 1 - y ^ 2 - z ^ 2) (hp : p0 ^ 2 + p1 ^ 2 = 1 - y ^ 2)
    (hq : q0 ^ 2 + q1 ^ 2 = 1 - z ^ 2) (hpq : (p0 * q0 + p1 * q1) ^ 2 = y ^ 2 * z ^ 2) :
    x * √(p0 ^ 2 + p1 ^ 2) * (√3 / 2 * (y + z) + (1 - √3 / 2) * min y z) - y * z ^ 2
      ≤ y * hexH p0 p1 + z * hexH q0 q1 := by
  set n := √(p0 ^ 2 + p1 ^ 2) with hnd
  set Hp := hexH p0 p1
  set Hq := hexH q0 q1
  set Hr := hexH (-p1) p0
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hP2 : 0 ≤ p0 ^ 2 + p1 ^ 2 := by positivity
  have hn1 : n ≤ 1 := by
    rw [hnd, Real.sqrt_le_one]; nlinarith
  have hx1 : x ≤ 1 := by nlinarith
  have hHp0 := hexH_nonneg p0 p1
  have hHq0 := hexH_nonneg q0 q1
  have hHr0 := hexH_nonneg (-p1) p0
  have hHp1 : Hp ≤ 1 := le_trans (hexH_le p0 p1) hn1
  -- d = det(p, q)、|d| = x、|p·q| = y z
  set d := p0 * q1 - p1 * q0 with hdd
  have hd2 : d ^ 2 = x ^ 2 := by
    have : d ^ 2 = (p0 ^ 2 + p1 ^ 2) * (q0 ^ 2 + q1 ^ 2) - (p0 * q0 + p1 * q1) ^ 2 := by ring
    rw [this, hp, hq, hpq, hx2]; ring
  have hda : |d| = x := by
    rw [← abs_of_nonneg hx]; exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 hd2
  have hpqa : |p0 * q0 + p1 * q1| = y * z := by
    rw [← abs_of_nonneg (mul_nonneg hy hz)]
    exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 (by rw [hpq]; ring)
  -- d p⊥ = |p|² q − (p·q) p
  have e0 : d * (-p1) = (p0 ^ 2 + p1 ^ 2) * q0 + (-(p0 * q0 + p1 * q1)) * p0 := by ring
  have e1 : d * p0 = (p0 ^ 2 + p1 ^ 2) * q1 + (-(p0 * q0 + p1 * q1)) * p1 := by ring
  have htri : x * Hr ≤ (p0 ^ 2 + p1 ^ 2) * Hq + y * z * Hp := by
    have h := hexH_add ((p0 ^ 2 + p1 ^ 2) * q0) ((p0 ^ 2 + p1 ^ 2) * q1)
      ((-(p0 * q0 + p1 * q1)) * p0) ((-(p0 * q0 + p1 * q1)) * p1)
    rw [← e0, ← e1, hexH_smul, hexH_smul, hexH_smul, hda, abs_neg, hpqa,
      abs_of_nonneg hP2] at h
    exact h
  have hP1 : p0 ^ 2 + p1 ^ 2 ≤ 1 := by nlinarith
  have hq1 : (p0 ^ 2 + p1 ^ 2) * Hq ≤ Hq := by nlinarith
  have hyz : y * z * Hp ≤ y * z := by nlinarith [mul_nonneg hy hz]
  have hHq : x * Hr - y * z ≤ Hq := by linarith
  -- y Hp + z Hr ≥ n (ρ(y + z) + (1 − ρ) min(y, z))
  have hge1 := hexH_ge p0 p1
  have hge2 := hexH_ge (-p1) p0
  rw [show (-p1) ^ 2 + p0 ^ 2 = p0 ^ 2 + p1 ^ 2 by ring] at hge2
  have hperp := hexH_perp p0 p1
  have hmin : n * (√3 / 2 * (y + z) + (1 - √3 / 2) * min y z) ≤ y * Hp + z * Hr := by
    rcases le_total y z with h | h
    · rw [min_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_left hperp hy, mul_le_mul_of_nonneg_left hge2 (sub_nonneg.2 h)]
    · rw [min_eq_right h]
      nlinarith [mul_le_mul_of_nonneg_left hperp hz, mul_le_mul_of_nonneg_left hge1 (sub_nonneg.2 h)]
  have hA := mul_le_mul_of_nonneg_left hmin hx
  have hB := mul_le_mul_of_nonneg_left hHq hz
  have hC : x * (y * Hp) ≤ y * Hp := by
    linear_combination mul_nonneg (sub_nonneg.2 hx1) (mul_nonneg hy hHp0)
  linear_combination hA + hB + hC

/-! ## 4. 管の補題の核 -/

theorem sqrt3_bounds_hex : 1732 / 1000 ≤ √3 ∧ √3 ≤ 17321 / 10000 := by
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg _
  have h := sqrt3_sq
  constructor <;> nlinarith

/-- `0 ≤ a ≤ 1`、`t² = 1 − a`、`a ≤ 1/25` なら `1 − 0.51 a ≤ t`（`t ≥ 0`）。 -/
theorem sqrt_one_sub_ge {a t : ℝ} (ht : 0 ≤ t) (h : t ^ 2 = 1 - a) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 25) :
    1 - 51 / 100 * a ≤ t := by
  refine le_of_sq_le_sq'' ht ?_
  rw [h]; nlinarith

/-- **`tube_core`**（17.4 (d)）：`x, y, z, P ≥ 0`、`x² = 1 − y² − z²`、`y² + z² ≤ 1/25`、`P² = 1 − y²` なら
`3/2 (x + y + z − 1) ≤ ρ x √(y² + z²) + x P (ρ(y + z) + (1 − ρ) min(y, z)) − y z²`（ρ = √3/2）。
3 次の損は 17.4 より粗く `3.49 u³`（`y z² ≤ u³`、`M ≤ 2u`）で、2 次の利得 `0.75 u²` に収まる（u ≤ 1/5）。 -/
theorem tube_core {x y z P : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hP : 0 ≤ P)
    (hx2 : x ^ 2 = 1 - y ^ 2 - z ^ 2) (hu : y ^ 2 + z ^ 2 ≤ 1 / 25) (hP2 : P ^ 2 = 1 - y ^ 2) :
    3 / 2 * (x + y + z - 1) ≤ √3 / 2 * x * √(y ^ 2 + z ^ 2)
      + x * P * (√3 / 2 * (y + z) + (1 - √3 / 2) * min y z) - y * z ^ 2 := by
  obtain ⟨hr1, hr2⟩ := sqrt3_bounds_hex
  set r := √3 with hrd
  set u := √(y ^ 2 + z ^ 2) with hud
  set M := r / 2 * (y + z) + (1 - r / 2) * min y z with hMd
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hu1 : u ≤ 1 / 5 := le_of_sq_le_sq'' (by norm_num) (by rw [hu2]; linarith)
  have hyu : y ≤ u := le_of_sq_le_sq'' hu0 (by rw [hu2]; nlinarith)
  have hzu : z ≤ u := le_of_sq_le_sq'' hu0 (by rw [hu2]; nlinarith)
  have hmin0 : 0 ≤ min y z := le_min hy hz
  have hminy : min y z ≤ y := min_le_left _ _
  have hM0 : 0 ≤ M := by
    have : 0 ≤ 1 - r / 2 := by linarith
    positivity
  have hM2 : M ≤ 2 * u := by
    have := mul_le_mul_of_nonneg_left hminy (show (0 : ℝ) ≤ 1 - r / 2 by linarith)
    have := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ r / 2 by linarith)
    nlinarith
  -- 1 次の部分：3/2 (y + z) ≤ ρ u + M（u ≥ 4/5 max + 3/5 min）
  have hF : 3 / 2 * (y + z) ≤ r / 2 * u + M := by
    rcases le_total z y with h | h
    · have hl : 4 / 5 * y + 3 / 5 * z ≤ u :=
        le_of_sq_le_sq'' hu0 (by rw [hu2]; nlinarith [sq_nonneg (3 / 5 * y - 4 / 5 * z)])
      have := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ r / 2 by linarith)
      rw [hMd, min_eq_right h]
      nlinarith [mul_le_mul_of_nonneg_right hr1 hy, mul_le_mul_of_nonneg_right hr1 hz]
    · have hl : 4 / 5 * z + 3 / 5 * y ≤ u :=
        le_of_sq_le_sq'' hu0 (by rw [hu2]; nlinarith [sq_nonneg (3 / 5 * z - 4 / 5 * y)])
      have := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ r / 2 by linarith)
      rw [hMd, min_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_right hr1 hy, mul_le_mul_of_nonneg_right hr1 hz]
  -- x、P の挟み込み
  have hxlo : 1 - 51 / 100 * u ^ 2 ≤ x :=
    sqrt_one_sub_ge hx (by rw [hu2]; linarith) (by positivity) (by linarith)
  have hxhi : x ≤ 1 - u ^ 2 / 2 := by
    have e : 1 - y ^ 2 - z ^ 2 = 1 - u ^ 2 := by rw [hu2]; ring
    have : x ^ 2 ≤ (1 - u ^ 2 / 2) ^ 2 := by rw [hx2, e]; nlinarith [sq_nonneg (u ^ 2)]
    exact le_of_sq_le_sq'' (by nlinarith) this
  have hPlo : 1 - 51 / 100 * y ^ 2 ≤ P :=
    sqrt_one_sub_ge hP hP2 (sq_nonneg y) (by nlinarith)
  -- 損を 1 つずつ
  have hT1 : r / 2 * u * (1 - 51 / 100 * u ^ 2) ≤ r / 2 * x * u := by
    have := mul_le_mul_of_nonneg_left hxlo (show (0 : ℝ) ≤ r / 2 * u by positivity)
    linarith
  have hxP : (1 - 51 / 100 * u ^ 2) * (1 - 51 / 100 * y ^ 2) ≤ x * P :=
    mul_le_mul hxlo hPlo (by nlinarith) hx
  have hT2 : (1 - 51 / 100 * u ^ 2) * (1 - 51 / 100 * y ^ 2) * M ≤ x * P * M :=
    mul_le_mul_of_nonneg_right hxP hM0
  have hT2' : 0 ≤ u ^ 2 * y ^ 2 * M := by positivity
  have hT3 : y * z ^ 2 ≤ u ^ 3 := by
    have : z ^ 2 ≤ u ^ 2 := by rw [hu2]; linarith [sq_nonneg y]
    calc y * z ^ 2 ≤ u * u ^ 2 := mul_le_mul hyu this (sq_nonneg z) hu0
      _ = u ^ 3 := by ring
  have hu3 : 0 ≤ u ^ 3 := by positivity
  have hL1 : r * u ^ 3 ≤ 17321 / 10000 * u ^ 3 := mul_le_mul_of_nonneg_right hr2 hu3
  have hL2 : u ^ 2 * M ≤ 2 * u ^ 3 := by
    linear_combination mul_le_mul_of_nonneg_left hM2 (sq_nonneg u)
  have hL3 : y ^ 2 * M ≤ u ^ 2 * M := by
    have : y ^ 2 ≤ u ^ 2 := by rw [hu2]; linarith [sq_nonneg z]
    exact mul_le_mul_of_nonneg_right this hM0
  have hL4 : u ^ 3 ≤ 1 / 5 * u ^ 2 := by
    linear_combination mul_le_mul_of_nonneg_left hu1 (sq_nonneg u)
  linarith [sq_nonneg u]

end PackLean.NS5L

/-! ## 5. 頂点は `prism 6 L` に入る、`inr 6 = √3/2` -/

namespace PackLean.NS5L

open Real PackLean.Formal
open scoped Pointwise

theorem inr6 : inr 6 = √3 / 2 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 ^ 2 = 3 := sqrt3_sq
  rw [inr, show ((6 : ℕ) : ℝ) = 6 by norm_num, tan_pi_div_six]
  field_simp

/-- `IsHexVert` の頂点（高さ `|y₂| ≤ L/2`）は `prism 6 L` に入る（17.9 節の指摘 4、`prism_vertex_mem` を使わない形）。 -/
theorem hexVert_mem {L : ℝ} {w0 w1 : ℝ} (hw : IsHexVert w0 w1) (y : E3) (h0 : y 0 = w0)
    (h1 : y 1 = w1) (h2 : |y 2| ≤ L / 2) : y ∈ prism 6 L := by
  refine ⟨fun k => ?_, h2⟩
  rw [h0, h1, inr6]
  have hs : √3 ^ 2 = 3 := sqrt3_sq
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg _
  have c1 : cos (π / 3) = 1 / 2 := cos_pi_div_three
  have s1 : sin (π / 3) = √3 / 2 := sin_pi_div_three
  have a : ∀ j : ℕ, 2 * π * (j : ℝ) / ((6 : ℕ) : ℝ) = j * (π / 3) := fun j => by push_cast; ring
  fin_cases k
  all_goals simp only [Fin.isValue] at *
  all_goals rw [a]
  · norm_num
    rcases hw with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> nlinarith
  · norm_num [c1, s1]
    rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> nlinarith
  · have e : ((2 : ℕ) : ℝ) * (π / 3) = π - π / 3 := by push_cast; ring
    rw [e, cos_pi_sub, sin_pi_sub, c1, s1]
    rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> nlinarith
  · have e : ((3 : ℕ) : ℝ) * (π / 3) = π := by push_cast; ring
    rw [e, cos_pi, sin_pi]
    rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> nlinarith
  · have e : ((4 : ℕ) : ℝ) * (π / 3) = π / 3 + π := by push_cast; ring
    rw [e, cos_add_pi, sin_add_pi, c1, s1]
    rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> nlinarith
  · have e : ((5 : ℕ) : ℝ) * (π / 3) = 2 * π - π / 3 := by push_cast; ring
    rw [e, cos_two_pi_sub, sin_two_pi_sub, c1, s1]
    rcases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> nlinarith

/-- 置き方の行列の 2 行は直交する（`i ≠ j`）。17.1 の `p_j·p_k = −c_j c_k` の元。 -/
theorem rotMat_row_dot (g : Motion) {i j : Fin 3} (hij : i ≠ j) :
    rotMat g i 0 * rotMat g j 0 + rotMat g i 1 * rotMat g j 1 + rotMat g i 2 * rotMat g j 2 = 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
    (rotMat_mem_orthogonal g)) i) j
  simp only [Matrix.mul_apply, Matrix.one_apply_ne hij, Matrix.transpose_apply,
    Fin.sum_univ_three] at h
  linear_combination h

/-! ## 6. 組み立て：ふたの補題（17.4 (e)、17.9 の指摘 3 の形） -/

/-- 軸の近く（`x² ≥ 24/25`）：軸 i0 の行の水平の部分 `r`（`|r|² = 1 − x²`）、ほかの 2 行 `p`・`q`。
`3/2 (x + y + z − 1) ≤ x hexH r + y hexH p + z hexH q`（`hexH_ge`・`hex_pair`・`tube_core`）。 -/
theorem hex_near {x y z r0 r1 p0 p1 q0 q1 : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hb : 24 / 25 ≤ x ^ 2) (hr : r0 ^ 2 + r1 ^ 2 = 1 - x ^ 2)
    (hp : p0 ^ 2 + p1 ^ 2 = 1 - y ^ 2) (hq : q0 ^ 2 + q1 ^ 2 = 1 - z ^ 2)
    (hpq : (p0 * q0 + p1 * q1) ^ 2 = y ^ 2 * z ^ 2) :
    3 / 2 * (x + y + z - 1) ≤ x * hexH r0 r1 + y * hexH p0 p1 + z * hexH q0 q1 := by
  have hx2 : x ^ 2 = 1 - y ^ 2 - z ^ 2 := by linarith
  have hu : y ^ 2 + z ^ 2 ≤ 1 / 25 := by linarith
  have hP0 : 0 ≤ √(p0 ^ 2 + p1 ^ 2) := Real.sqrt_nonneg _
  have hP2 : √(p0 ^ 2 + p1 ^ 2) ^ 2 = 1 - y ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hp]
  have ht := tube_core hx hy hz hP0 hx2 hu hP2
  have hpair := hex_pair hx hy hz hx2 hp hq hpq
  have hge := hexH_ge r0 r1
  rw [show r0 ^ 2 + r1 ^ 2 = y ^ 2 + z ^ 2 by rw [hr]; linarith] at hge
  have := mul_le_mul_of_nonneg_left hge hx
  linarith

/-- **ふたの数の部分。** 置き方の行列の第 3 列 `c`（単位）と各行の水平の部分 `(P0 i, P1 i)` について、
`L ≤ 3/2` なら `L (Σ|cᵢ| − 1) ≤ Σ |cᵢ| hexH(Pᵢ)`。ある軸で `cᵢ² ≥ 24/25` なら `hex_near`、
なければ `hexH_ge` と `cap_ineq_far`（`3/2 ≤ 1733/1000·√3/2`）。 -/
theorem cap_hex_real {L : ℝ} (hL2 : L ≤ 3 / 2) (c P0 P1 : Fin 3 → ℝ)
    (hrow : ∀ i, P0 i ^ 2 + P1 i ^ 2 + c i ^ 2 = 1)
    (hdot : ∀ i j, i ≠ j → P0 i * P0 j + P1 i * P1 j + c i * c j = 0)
    (hcol : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1) :
    L * (|c 0| + |c 1| + |c 2| - 1) ≤
      |c 0| * hexH (P0 0) (P1 0) + |c 1| * hexH (P0 1) (P1 1) + |c 2| * hexH (P0 2) (P1 2) := by
  have e0 := abs_nonneg (c 0)
  have e1 := abs_nonneg (c 1)
  have e2 := abs_nonneg (c 2)
  have q0 := sq_abs (c 0)
  have q1 := sq_abs (c 1)
  have q2 := sq_abs (c 2)
  have hS : 1 ≤ |c 0| + |c 1| + |c 2| := by
    nlinarith [mul_nonneg e0 e1, mul_nonneg e1 e2, mul_nonneg e0 e2]
  have hLS : L * (|c 0| + |c 1| + |c 2| - 1) ≤ 3 / 2 * (|c 0| + |c 1| + |c 2| - 1) :=
    mul_le_mul_of_nonneg_right hL2 (by linarith)
  have hd : ∀ i j, i ≠ j → (P0 i * P0 j + P1 i * P1 j) ^ 2 = |c i| ^ 2 * |c j| ^ 2 := by
    intro i j hij
    rw [sq_abs, sq_abs, show P0 i * P0 j + P1 i * P1 j = -(c i * c j) by linarith [hdot i j hij]]
    ring
  have hr : ∀ i, P0 i ^ 2 + P1 i ^ 2 = 1 - |c i| ^ 2 := fun i => by rw [sq_abs]; linarith [hrow i]
  have hcol' : |c 0| ^ 2 + |c 1| ^ 2 + |c 2| ^ 2 = 1 := by rw [q0, q1, q2]; exact hcol
  by_cases hn : ∃ i, 24 / 25 ≤ c i ^ 2
  · obtain ⟨i, hi⟩ := hn
    fin_cases i
    · have := hex_near e0 e1 e2 hcol' (by rw [q0]; exact hi) (hr 0) (hr 1) (hr 2)
        (hd 1 2 (by decide))
      linarith
    · have := hex_near e1 e0 e2 (by linarith) (by rw [q1]; exact hi) (hr 1) (hr 0) (hr 2)
        (hd 0 2 (by decide))
      linarith
    · have := hex_near e2 e0 e1 (by linarith) (by rw [q2]; exact hi) (hr 2) (hr 0) (hr 1)
        (hd 0 1 (by decide))
      linarith
  · rw [not_exists] at hn
    have hb : ∀ i, c i ^ 2 ≤ 24 / 25 := fun i => (not_le.1 (hn i)).le
    have hfar := cap_ineq_far (c 0) (c 1) (c 2) hcol (hb 0) (hb 1) (hb 2)
    have hg : ∀ i, √3 / 2 * (|c i| * √(1 - c i ^ 2)) ≤ |c i| * hexH (P0 i) (P1 i) := fun i => by
      have h := hexH_ge (P0 i) (P1 i)
      rw [show P0 i ^ 2 + P1 i ^ 2 = 1 - c i ^ 2 by linarith [hrow i]] at h
      have := mul_le_mul_of_nonneg_left h (abs_nonneg (c i))
      linarith
    obtain ⟨hr1, _⟩ := sqrt3_bounds_hex
    have h3 : 0 ≤ √3 / 2 := by positivity
    have hA := mul_le_mul_of_nonneg_left hfar h3
    have hB : 3 / 2 * (|c 0| + |c 1| + |c 2| - 1)
        ≤ √3 / 2 * (1733 / 1000 * (|c 0| + |c 1| + |c 2| - 1)) := by
      have := mul_nonneg (show (0 : ℝ) ≤ √3 / 2 * (1733 / 1000) - 3 / 2 by linarith)
        (show (0 : ℝ) ≤ |c 0| + |c 1| + |c 2| - 1 by linarith)
      linarith
    linarith [hg 0, hg 1, hg 2]

/-- **`cap_face_hex`（ふたの補題、正六角柱）。** `0 < L ≤ 3/2`・`0 ≤ s < 2L` で `prism 6 L` が辺 `s` の容器に
入る置き方 `g` なら、`τ = ±1` について `τ (g⁻¹ 0)₂ < L/2`。点は 3 軸とも `hexH_attain` の頂点で高さ `−τL/2`
（17.9 の指摘 3）。 -/
theorem cap_face_hex {L s : ℝ} (hL : 0 < L) (hL2 : L ≤ 3 / 2) (hs0 : 0 ≤ s) (hs : s < 2 * L)
    (g : Motion) (hin : g '' prism 6 L ⊆ s • cube) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) :
    τ * g.symm 0 2 < L / 2 := by
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have hτa : |τ| = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  let σ : Fin 3 → ℝ := fun i => if 0 ≤ τ * rotMat g i 2 then 1 else -1
  have hσpm : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    simp only [σ]; split_ifs <;> simp
  have hσ : ∀ i, τ * rotMat g i 2 = σ i * |rotMat g i 2| := fun i => by
    have : |rotMat g i 2| = |τ * rotMat g i 2| := by rw [abs_mul, hτa, one_mul]
    rw [this]
    simp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  choose w0 w1 hw he using fun i => hexH_attain (rotMat g i 0) (rotMat g i 1) (σ i) (hσpm i)
  let v : Fin 3 → E3 := fun i => !₂[w0 i, w1 i, -(τ * (L / 2))]
  have hv : ∀ i, v i ∈ prism 6 L := fun i => by
    refine hexVert_mem (hw i) (v i) rfl rfl ?_
    change |-(τ * (L / 2))| ≤ L / 2
    rw [abs_neg, abs_mul, hτa, one_mul, abs_of_pos (by linarith)]
  have hb := face_bound hs0 g hin ![0, 0, τ] v hv
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add] at hb
  have hu : ∀ i, rotMat g i 2 * τ * (∑ j, rotMat g i j * v i j)
      = -(|rotMat g i 2| * hexH (rotMat g i 0) (rotMat g i 1)) - L / 2 * rotMat g i 2 ^ 2 := by
    intro i
    have hsum : ∑ j, rotMat g i j * v i j
        = (rotMat g i 0 * w0 i + rotMat g i 1 * w1 i) - τ * (L / 2) * rotMat g i 2 := by
      rw [Fin.sum_univ_three]
      change rotMat g i 0 * w0 i + rotMat g i 1 * w1 i + rotMat g i 2 * (-(τ * (L / 2))) = _
      ring
    have hσ2 : σ i ^ 2 = 1 := by rcases hσpm i with h | h <;> rw [h] <;> norm_num
    rw [hsum]
    have e : rotMat g i 2 * τ * (rotMat g i 0 * w0 i + rotMat g i 1 * w1 i)
        = |rotMat g i 2| * (σ i * (rotMat g i 0 * w0 i + rotMat g i 1 * w1 i)) := by
      rw [mul_comm (rotMat g i 2) τ, hσ i]; ring
    rw [show rotMat g i 2 * τ * (rotMat g i 0 * w0 i + rotMat g i 1 * w1 i
        - τ * (L / 2) * rotMat g i 2)
        = rotMat g i 2 * τ * (rotMat g i 0 * w0 i + rotMat g i 1 * w1 i)
          - τ ^ 2 * (L / 2) * rotMat g i 2 ^ 2 by ring, e, he i, hτ2]
    ring
  have ha : ∀ i, |rotMat g i 2 * τ| = |rotMat g i 2| := fun i => by
    rw [abs_mul, hτa, mul_one]
  simp only [Fin.sum_univ_three] at hu
  rw [hu 0, hu 1, hu 2, ha 0, ha 1, ha 2] at hb
  have hcol := rotMat_col_sq g 2
  have hreal := cap_hex_real hL2 (fun i => rotMat g i 2) (fun i => rotMat g i 0)
    (fun i => rotMat g i 1) (fun i => by linarith [rotMat_row_sq g i])
    (fun i j hij => by linarith [rotMat_row_dot g hij]) hcol
  have e0 := abs_nonneg (rotMat g 0 2)
  have e1 := abs_nonneg (rotMat g 1 2)
  have e2 := abs_nonneg (rotMat g 2 2)
  have hS : 1 ≤ |rotMat g 0 2| + |rotMat g 1 2| + |rotMat g 2 2| := by
    nlinarith [mul_nonneg e0 e1, mul_nonneg e1 e2, mul_nonneg e0 e2, sq_abs (rotMat g 0 2),
      sq_abs (rotMat g 1 2), sq_abs (rotMat g 2 2)]
  have hA : s / 2 * (|rotMat g 0 2| + |rotMat g 1 2| + |rotMat g 2 2|)
      < L * (|rotMat g 0 2| + |rotMat g 1 2| + |rotMat g 2 2|) := by nlinarith
  have hLc : L / 2 * rotMat g 0 2 ^ 2 + L / 2 * rotMat g 1 2 ^ 2 + L / 2 * rotMat g 2 2 ^ 2
      = L / 2 := by linear_combination (L / 2) * hcol
  linarith

/-- `Orbit.prism_not_fitsRefl_two_of_side0` の写しで、ふたを `cap_face_hex` に替えたもの：
`0 < L ≤ 3/2`・`0 ≤ s < 2L` で、入るどの置き方でも面 0 が中心を内側に置けば、`prism 6 L` 2 個は
辺 `s` の立方体に入らない（鏡映込み）。 -/
theorem prism6_not_fitsRefl_two_of_side0 {L s : ℝ} (hL : 0 < L) (hL2 : L ≤ 3 / 2)
    (hs0 : 0 ≤ s) (hs : s < 2 * L)
    (h0 : ∀ g : Motion, g '' prism 6 L ⊆ s • cube → g.symm 0 0 < inr 6) :
    ¬ FitsRefl (prism 6 L) cube 2 s := by
  refine not_fitsWith_two_of_centre fun g _ hin => zero_mem_interior_image g ?_
  refine mem_interior_prism (side_of_side0 (by norm_num) h0 g hin) (abs_lt.2 ⟨?_, ?_⟩)
  · have := cap_face_hex hL hL2 hs0 hs g hin (-1) (Or.inr rfl)
    linarith
  · have := cap_face_hex hL hL2 hs0 hs g hin 1 (Or.inl rfl)
    linarith

end PackLean.NS5L

#print axioms PackLean.NS5L.cap_face_hex
#print axioms PackLean.NS5L.prism6_not_fitsRefl_two_of_side0
#print axioms PackLean.NS5L.rotMat_row_dot

#print axioms PackLean.NS5L.hexVert_mem
#print axioms PackLean.NS5L.cap_ineq_far
#print axioms PackLean.NS5L.hexH_perp
#print axioms PackLean.NS5L.hexH_attain
#print axioms PackLean.NS5L.hex_pair
#print axioms PackLean.NS5L.tube_core
