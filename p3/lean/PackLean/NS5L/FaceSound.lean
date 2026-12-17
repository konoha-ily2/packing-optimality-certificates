import PackLean.NS5L.Orbit
import PackLean.NS5L.Core

/-!
# NS5L 段 1：面の葉 F の健全性（`Core.faceOk` の意味、2026-12-02）

設計 `plan/NS5L_design.md` 3 節 案 B。`Core.faceOk c h D R vp vm = true` で、置き方 `g` の行列の
成分が区間に入り（`D·R i j ∈ R i j`）、点 `vp i / D`・`vm i / D` が駒 `K` の中、`s/2 ≤ c/D` なら、
`g` が `K` を辺 `s` の容器に入れるとき `D·(g⁻¹ 0)₀ < h`（面 0 が中心を内側に置く）。

* 区間の包含（和・定数倍・ずらし・正負の部分・積の上界）は実数で示す（`IvMem`）。
* 軸ごとの点は `bᵢ = R i 0` の符号で `vp i`・`vm i` から選ぶ（`face_bound` の点は `g` ごとに選んでよい）。
* 置き方 `g` は鏡映込みの何でもよい（`R` が回転でなくても、成分が区間に入れば受理は意味を持つ）。

* 4・5 節：四元数の箱の上の 2 次式の下界 `quadLo` と、回転の成分の区間の確かめ `entryOk` の健全性
  （`N·R i j` の式は `Formal/QuadSem.rqList` と同じ、`quadE_rqTerms`）。

残り（箱の木につなぐ所）：`Formal/Charts.ChartPt` から `entryOk_sound` の仮定（`N > 0`・`N x = …`）への
橋渡し、木の被覆（`Formal/BoxTree`）、幅の葉、対称で割る葉。鏡映は `Mirror.lean` で済（Lean で証明済み）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.NS5L.Core
open scoped Pointwise

noncomputable section

/-! ## 1. 区間の包含 -/

/-- 実数 `x` が整数の区間 `I` に入る（`x` は分母 `D` を掛けた後の値）。 -/
def IvMem (x : ℝ) (I : Iv) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ I.hi

theorem ivMem_add {x y : ℝ} {I J : Iv} (hx : IvMem x I) (hy : IvMem y J) :
    IvMem (x + y) (I.add J) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  simp only [IvMem, Iv.add]
  push_cast
  exact ⟨by linarith, by linarith⟩

theorem ivMem_scale {x : ℝ} {I : Iv} (c : ℤ) (hx : IvMem x I) : IvMem (x * c) (I.scale c) := by
  obtain ⟨h1, h2⟩ := hx
  unfold Iv.scale
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    simp only [IvMem]
    push_cast
    exact ⟨mul_le_mul_of_nonneg_right h1 hc', mul_le_mul_of_nonneg_right h2 hc'⟩
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hc).le
    simp only [IvMem]
    push_cast
    exact ⟨mul_le_mul_of_nonpos_right h2 hc', mul_le_mul_of_nonpos_right h1 hc'⟩

theorem ivMem_shift {x : ℝ} {I : Iv} (c : ℤ) (hx : IvMem x I) : IvMem (x + c) (I.shift c) := by
  obtain ⟨h1, h2⟩ := hx
  simp only [IvMem, Iv.shift]
  push_cast
  exact ⟨by linarith, by linarith⟩

theorem ivMem_pos {x : ℝ} {I : Iv} (h0 : 0 ≤ x) (hx : IvMem x I) : IvMem x I.pos := by
  obtain ⟨h1, h2⟩ := hx
  simp only [IvMem, Iv.pos]
  push_cast
  exact ⟨max_le h1 h0, le_max_of_le_left h2⟩

theorem ivMem_neg {x : ℝ} {I : Iv} (h0 : x ≤ 0) (hx : IvMem x I) : IvMem x I.neg := by
  obtain ⟨h1, h2⟩ := hx
  simp only [IvMem, Iv.neg]
  push_cast
  exact ⟨min_le_of_left_le h1, le_min h2 h0⟩

/-- 区間の積は 4 つの角の最大で上から押さえられる。 -/
theorem mul_le_max4 {a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 : x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with h | h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hb h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right ha h)
  have h2 : a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with h | h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hd h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hc h)
  have h3 : b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with h | h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hd h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hc h)
  exact h1.trans (max_le (h2.trans (le_max_left _ _)) (h3.trans (le_max_right _ _)))

theorem le_mulHi {x y : ℝ} {I J : Iv} (hx : IvMem x I) (hy : IvMem y J) :
    x * y ≤ (mulHi I J : ℝ) := by
  unfold mulHi
  push_cast
  exact mul_le_max4 hx.1 hx.2 hy.1 hy.2

/-- 行の値 `Σⱼ Xⱼ vⱼ`（`Xⱼ = D R i j`、`vⱼ` は分子）。 -/
def rowE (X : Fin 3 → ℝ) (v : Fin 3 → ℤ) : ℝ := X 0 * v 0 + (X 1 * v 1 + X 2 * v 2)

theorem rowIv_mem {X : Fin 3 → ℝ} {r : Fin 3 → Iv} (hr : ∀ j, IvMem (X j) (r j))
    (v : Fin 3 → ℤ) : IvMem (rowE X v) (rowIv r v) :=
  ivMem_add (ivMem_scale _ (hr 0)) (ivMem_add (ivMem_scale _ (hr 1)) (ivMem_scale _ (hr 2)))

/-! ## 2. 軸 1 本の項 -/

/-- `bᵢ ≥ 0` の側：`X₀ (rowE X vp + c D) ≤ termHi`。 -/
theorem termHi_pos {c D : ℤ} {r : Fin 3 → Iv} {vp vm : Fin 3 → ℤ} {X : Fin 3 → ℝ}
    (hr : ∀ j, IvMem (X j) (r j)) (h0 : 0 ≤ X 0) :
    X 0 * (rowE X vp + c * D) ≤ (termHi c D r vp vm : ℝ) := by
  have hm := le_mulHi (hr 0) (ivMem_shift (c * D) (rowIv_mem hr vp))
  have hm' := le_mulHi (ivMem_pos h0 (hr 0)) (ivMem_shift (c * D) (rowIv_mem hr vp))
  push_cast at hm hm'
  unfold termHi
  split_ifs with ha hb
  · exact hm
  · have := (hr 0).2
    have hb' : ((r 0).hi : ℝ) < 0 := by exact_mod_cast hb
    linarith
  · rw [Int.cast_max]
    exact le_max_of_le_left hm'

/-- `bᵢ < 0` の側：`X₀ (rowE X vm − c D) ≤ termHi`。 -/
theorem termHi_neg {c D : ℤ} {r : Fin 3 → Iv} {vp vm : Fin 3 → ℤ} {X : Fin 3 → ℝ}
    (hr : ∀ j, IvMem (X j) (r j)) (h0 : X 0 < 0) :
    X 0 * (rowE X vm - c * D) ≤ (termHi c D r vp vm : ℝ) := by
  have hm := le_mulHi (hr 0) (ivMem_shift (-(c * D)) (rowIv_mem hr vm))
  have hm' := le_mulHi (ivMem_neg h0.le (hr 0)) (ivMem_shift (-(c * D)) (rowIv_mem hr vm))
  push_cast at hm hm'
  rw [← sub_eq_add_neg] at hm hm'
  unfold termHi
  split_ifs with ha hb
  · have := (hr 0).1
    have ha' : (0 : ℝ) < (r 0).lo := by exact_mod_cast ha
    linarith
  · exact hm
  · rw [Int.cast_max]
    exact le_max_of_le_right hm'

/-! ## 3. 面の葉 F の健全性 -/

/-- **面の葉 F の健全性。** `faceOk c h D R vp vm = true`、置き方 `g` の行列の成分が区間に入り、
点が駒の中、`D s/2 ≤ c` なら、`g` が `K` を辺 `s` の容器に入れるとき `D (g⁻¹ 0)₀ < h`。 -/
theorem faceOk_sound {K : Set E3} {s : ℝ} (hs : 0 ≤ s) {c h D : ℤ} (hD : 0 < D)
    (hc : (D : ℝ) * s / 2 ≤ c) (g : Motion) (hin : g '' K ⊆ s • cube)
    (R : Fin 3 → Fin 3 → Iv) (hR : ∀ i j, IvMem (D * rotMat g i j) (R i j))
    (vp vm : Fin 3 → Fin 3 → ℤ)
    (hvp : ∀ i, ∃ x ∈ K, ∀ j, (D : ℝ) * x j = vp i j)
    (hvm : ∀ i, ∃ x ∈ K, ∀ j, (D : ℝ) * x j = vm i j)
    (hok : faceOk c h D R vp vm = true) : (D : ℝ) * g.symm 0 0 < h := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  choose xp hxpK hxp using hvp
  choose xm hxmK hxm using hvm
  let v : Fin 3 → E3 := fun i => if 0 ≤ rotMat g i 0 then xp i else xm i
  have hv : ∀ i, v i ∈ K := fun i => by
    simp only [v]; split_ifs
    · exact hxpK i
    · exact hxmK i
  have hb := face_bound hs g hin ![1, 0, 0] v hv
  have e0 : ∑ k, (![1, 0, 0] : Fin 3 → ℝ) k * g.symm 0 k = g.symm 0 0 := by
    simp [Fin.sum_univ_three]
  have e1 : ∀ i, ∑ k, rotMat g i k * (![1, 0, 0] : Fin 3 → ℝ) k = rotMat g i 0 := fun i => by
    simp [Fin.sum_univ_three]
  simp only [e0, e1] at hb
  -- 軸ごとの項
  have hterm : ∀ i, (D : ℝ) ^ 3 * (s / 2 * |rotMat g i 0|
      + rotMat g i 0 * ∑ j, rotMat g i j * v i j) ≤ (termHi c D (R i) (vp i) (vm i) : ℝ) := by
    intro i
    let X : Fin 3 → ℝ := fun j => D * rotMat g i j
    have hr : ∀ j, IvMem (X j) (R i j) := fun j => hR i j
    by_cases hb0 : 0 ≤ rotMat g i 0
    · have hvi : v i = xp i := if_pos hb0
      have hrow : rowE X (vp i) = (D : ℝ) ^ 2 * ∑ j, rotMat g i j * v i j := by
        simp only [rowE, X, hvi, Fin.sum_univ_three, ← hxp]
        ring
      have hX0 : 0 ≤ X 0 := mul_nonneg hD'.le hb0
      have key := termHi_pos (c := c) (D := D) (vp := vp i) (vm := vm i) hr hX0
      rw [hrow] at key
      have hcD : (D : ℝ) * (D * (s / 2)) ≤ c * D := by nlinarith
      rw [abs_of_nonneg hb0]
      have : (D : ℝ) ^ 3 * (s / 2 * rotMat g i 0 + rotMat g i 0 * ∑ j, rotMat g i j * v i j)
          = X 0 * ((D : ℝ) ^ 2 * ∑ j, rotMat g i j * v i j + D * (D * (s / 2))) := by
        simp only [X]; ring
      rw [this]
      refine le_trans ?_ key
      exact mul_le_mul_of_nonneg_left (by linarith) hX0
    · have hb0' : rotMat g i 0 < 0 := not_le.1 hb0
      have hvi : v i = xm i := if_neg hb0
      have hrow : rowE X (vm i) = (D : ℝ) ^ 2 * ∑ j, rotMat g i j * v i j := by
        simp only [rowE, X, hvi, Fin.sum_univ_three, ← hxm]
        ring
      have hX0 : X 0 < 0 := mul_neg_of_pos_of_neg hD' hb0'
      have key := termHi_neg (c := c) (D := D) (vp := vp i) (vm := vm i) hr hX0
      rw [hrow] at key
      have hcD : (D : ℝ) * (D * (s / 2)) ≤ c * D := by nlinarith
      rw [abs_of_neg hb0']
      have : (D : ℝ) ^ 3 * (s / 2 * -rotMat g i 0 + rotMat g i 0 * ∑ j, rotMat g i j * v i j)
          = X 0 * ((D : ℝ) ^ 2 * ∑ j, rotMat g i j * v i j - D * (D * (s / 2))) := by
        simp only [X]; ring
      rw [this]
      refine le_trans ?_ key
      exact mul_le_mul_of_nonpos_left (by linarith) hX0.le
  -- 和と受理
  have hok' := of_decide_eq_true hok
  have hokR : ((termHi c D (R 0) (vp 0) (vm 0) + termHi c D (R 1) (vp 1) (vm 1)
      + termHi c D (R 2) (vp 2) (vm 2) : ℤ) : ℝ) < ((h * D * D : ℤ) : ℝ) := by
    exact_mod_cast hok'
  push_cast at hokR
  have hb3 := mul_le_mul_of_nonneg_left hb (pow_nonneg hD'.le 3)
  simp only [Fin.sum_univ_three] at hb3 hterm
  have t0 := hterm 0
  have t1 := hterm 1
  have t2 := hterm 2
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  have hfin : (D : ℝ) ^ 2 * ((D : ℝ) * g.symm 0 0) < (D : ℝ) ^ 2 * h := by
    nlinarith
  exact lt_of_mul_lt_mul_left hfin hD2.le

/-- 角柱の面 0 への当てはめ：`h ≤ D·ρ` なら `(g⁻¹ 0)₀ < ρ`。 -/
theorem prism_face0_of_faceOk {m : ℕ} {L s : ℝ} (hs : 0 ≤ s) {c h D : ℤ} (hD : 0 < D)
    (hc : (D : ℝ) * s / 2 ≤ c) (hh : (h : ℝ) ≤ D * inr m) (g : Motion)
    (hin : g '' prism m L ⊆ s • cube)
    (R : Fin 3 → Fin 3 → Iv) (hR : ∀ i j, IvMem (D * rotMat g i j) (R i j))
    (vp vm : Fin 3 → Fin 3 → ℤ)
    (hvp : ∀ i, ∃ x ∈ prism m L, ∀ j, (D : ℝ) * x j = vp i j)
    (hvm : ∀ i, ∃ x ∈ prism m L, ∀ j, (D : ℝ) * x j = vm i j)
    (hok : faceOk c h D R vp vm = true) : g.symm 0 0 < inr m := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have := faceOk_sound hs hD hc g hin R hR vp vm hvp hvm hok
  have h2 : (D : ℝ) * g.symm 0 0 < D * inr m := lt_of_lt_of_le this hh
  exact lt_of_mul_lt_mul_left h2 hD'.le

/-! ## 4. 四元数の箱の上の 2 次式の下界（`Core.quadLo` の健全性） -/

/-- 区間の積は 4 つの角の最小で下から押さえられる。 -/
theorem min4_le_mul {a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  have h1 : min (a * y) (b * y) ≤ x * y := by
    rcases le_total 0 y with h | h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right ha h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_right hb h)
  have h2 : min (a * c) (a * d) ≤ a * y := by
    rcases le_total 0 a with h | h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hc h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hd h)
  have h3 : min (b * c) (b * d) ≤ b * y := by
    rcases le_total 0 b with h | h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hc h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hd h)
  exact (le_min ((min_le_left _ _).trans h2) ((min_le_right _ _).trans h3)).trans h1

theorem mulLo_le {x y : ℝ} {I J : Iv} (hx : IvMem x I) (hy : IvMem y J) :
    (mulLo I J : ℝ) ≤ x * y := by
  unfold mulLo
  push_cast
  exact min4_le_mul hx.1 hx.2 hy.1 hy.2

/-- 2 次式 `Σ C·q_a·q_b` の値。 -/
def quadE (q : Fin 4 → ℝ) : List (ℤ × Fin 4 × Fin 4) → ℝ
  | [] => 0
  | (C, a, b) :: t => C * (q a * q b) + quadE q t

/-- **`quadLo` の健全性**：箱の中の四元数 `q` で、2 次式の値は `quadLo` 以上。 -/
theorem quadLo_le {q : Fin 4 → ℝ} {B : Fin 4 → Iv} (hq : ∀ a, IvMem (q a) (B a)) :
    ∀ T : List (ℤ × Fin 4 × Fin 4), (quadLo B T : ℝ) ≤ quadE q T
  | [] => by simp [quadLo, quadE]
  | (C, a, b) :: t => by
      have ih := quadLo_le hq t
      simp only [quadLo, quadE]
      push_cast
      have hterm : ((if 0 ≤ C then C * mulLo (B a) (B b) else C * mulHi (B a) (B b) : ℤ) : ℝ)
          ≤ C * (q a * q b) := by
        split_ifs with hC
        · have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC
          push_cast
          exact mul_le_mul_of_nonneg_left (mulLo_le (hq a) (hq b)) hC'
        · have hC' : (C : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hC).le
          push_cast
          exact mul_le_mul_of_nonpos_left (le_mulHi (hq a) (hq b)) hC'
      push_cast at hterm
      linarith

/-! ## 5. 回転の成分の区間（`Core.entryOk` の健全性） -/

theorem quadE_append (q : Fin 4 → ℝ) :
    ∀ T U : List (ℤ × Fin 4 × Fin 4), quadE q (T ++ U) = quadE q T + quadE q U
  | [], U => by simp [quadE]
  | (C, a, b) :: t, U => by
      simp only [List.cons_append, quadE, quadE_append q t U]
      ring

theorem quadE_sc (q : Fin 4 → ℝ) (k : ℤ) :
    ∀ T : List (ℤ × Fin 4 × Fin 4), quadE q (sc k T) = k * quadE q T
  | [] => by simp [sc, quadE]
  | (C, a, b) :: t => by
      have ih := quadE_sc q k t
      simp only [sc, List.map_cons] at ih ⊢
      simp only [quadE, ih]
      push_cast
      ring

/-- `N = |q|²`。 -/
theorem quadE_nTerms (q : Fin 4 → ℝ) :
    quadE q nTerms = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  simp [nTerms, quadE]
  ring

/-- `rqTerms` は `Formal/QuadSem.rqList` の成分（行 `i`・列 `j` は並びの `3 i + j` 番目）。 -/
theorem quadE_rqTerms (q : Fin 4 → ℝ) (i j : Fin 3) :
    quadE q (rqTerms i j)
      = (PackLean.Formal.QuadSem.rqList (q 0) (q 1) (q 2) (q 3)).getD (3 * i.val + j.val) 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rqTerms, rqTermsN, quadE, PackLean.Formal.QuadSem.rqList] <;> ring

/-- **`entryOk` の健全性**：箱の中の四元数 `q`（`N > 0`）で `N·x = N R i j の式` なら `lo ≤ D x ≤ hi`。 -/
theorem entryOk_sound {q : Fin 4 → ℝ} {B : Fin 4 → Iv} (hq : ∀ a, IvMem (q a) (B a))
    {D lo hi : ℤ} {i j : Fin 3} {x : ℝ} (hN : 0 < quadE q nTerms)
    (hP : quadE q nTerms * x = quadE q (rqTerms i j)) (hok : entryOk B D lo hi i j = true) :
    IvMem (D * x) ⟨lo, hi⟩ := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  have e1 := quadLo_le hq (sc D (rqTerms i j) ++ sc (-lo) nTerms)
  have e2 := quadLo_le hq (sc hi nTerms ++ sc (-D) (rqTerms i j))
  rw [quadE_append, quadE_sc, quadE_sc, ← hP] at e1 e2
  have h1' : (0 : ℝ) ≤ quadLo B (sc D (rqTerms i j) ++ sc (-lo) nTerms) := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ quadLo B (sc hi nTerms ++ sc (-D) (rqTerms i j)) := by exact_mod_cast h2
  push_cast at e1 e2
  refine ⟨?_, ?_⟩
  · show (lo : ℝ) ≤ D * x
    have h : (lo : ℝ) * quadE q nTerms ≤ (D * x) * quadE q nTerms := by linarith
    exact le_of_mul_le_mul_right h hN
  · show (D : ℝ) * x ≤ hi
    have h : (D * x) * quadE q nTerms ≤ (hi : ℝ) * quadE q nTerms := by linarith
    exact le_of_mul_le_mul_right h hN

end

end PackLean.NS5L
