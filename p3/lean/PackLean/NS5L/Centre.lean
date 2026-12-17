import PackLean.NS5L.Spec
import PackLean.NS5L.CapIneq
import PackLean.Formal.CubinoctLP

/-!
# NS5L 段 1：中心の補題（角柱を立方体の容器に 2 個、2026-12-02）

本家（platonic-packing の lean-optimality）の `no_packing_two_of_common_point`・`centre_of_box`・
`PolyPrism.pcap` と同じ式の形を、コードは写さずに自前で書いたもの。

1. `not_fitsWith_two_of_centre`（共通点の補題）：入るどの置き方 `g` でも容器の中心 0 が `g(K)` の内部に
   あれば、2 個は入らない（鏡映込みの置き方の集まり `G` のどれでも）。
2. `mem_interior_prism`・`zero_mem_interior_image`：`y = g⁻¹ 0` が角柱の全部の面で狭義の不等式を満たせば
   0 は `g(K)` の内部。
3. `face_bound`（面ごとの中心の補題）：面の法線 `β`、`b = Rβ`、軸ごとの点 `vᵢ ∈ K` について
   `⟨β, g⁻¹0⟩ ≤ s/2·Σ|bᵢ| + Σ bᵢ (R vᵢ)ᵢ`。
4. `cap_real`・`cap_face`（ふたの補題）：`s < 2L`・`L ≤ 17/10·ρ` なら上下の面は中心を内側に置く。
   点は内接円の上（方向は `R` の行の水平の成分の逆）で高さ `∓L/2`、核の不等式は `cap_ineq`。
5. `prism_not_fits_two_of_side`：側面の不等式（後の段で箱の木が示す）を仮定に、2 個は入らない
   （鏡映込み、したがって `Fits` でも）。

設計：`plan/NS5L_design.md` 2 節。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open scoped Pointwise

noncomputable section

/-! ## 1. 共通点の補題 -/

/-- **共通点の補題。** 入るどの置き方でも中心 0 が置いた駒の内部にあれば、2 個は入らない。 -/
theorem not_fitsWith_two_of_centre {G : Set Motion} {K C : Set E3} {s : ℝ}
    (h : ∀ g ∈ G, g '' K ⊆ s • C → (0 : E3) ∈ interior (g '' K)) :
    ¬ FitsWith G K C 2 s := by
  rintro ⟨g, hG, hin, hdis⟩
  exact Set.disjoint_left.1 (hdis 0 1 (by decide)) (h _ (hG 0) (hin 0)) (h _ (hG 1) (hin 1))

/-! ## 2. 面ごとの狭義の不等式から内部へ -/

/-- `g⁻¹ 0` が `K` の内部なら、0 は `g(K)` の内部。 -/
theorem zero_mem_interior_image {K : Set E3} (g : Motion) (h : g.symm 0 ∈ interior K) :
    (0 : E3) ∈ interior (g '' K) :=
  mem_interior.2 ⟨g '' interior K, Set.image_mono interior_subset,
    g.toHomeomorph.isOpenMap _ isOpen_interior, ⟨g.symm 0, h, by simp⟩⟩

/-- 角柱の全部の面で狭義の不等式を満たす点は、角柱の内部。 -/
theorem mem_interior_prism {m : ℕ} {L : ℝ} {y : E3}
    (hk : ∀ k : Fin m, cos (2 * π * (k : ℕ) / m) * y 0 + sin (2 * π * (k : ℕ) / m) * y 1 < inr m)
    (hz : |y 2| < L / 2) : y ∈ interior (prism m L) := by
  have h1 : IsOpen {y : E3 | ∀ k : Fin m,
      cos (2 * π * (k : ℕ) / m) * y 0 + sin (2 * π * (k : ℕ) / m) * y 1 < inr m} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {y : E3 | |y 2| < L / 2} := isOpen_lt (by fun_prop) continuous_const
  refine mem_interior.2 ⟨_ ∩ _, ?_, h1.inter h2, ⟨hk, hz⟩⟩
  intro z hz
  exact ⟨fun k => (hz.1 k).le, hz.2.le⟩

/-! ## 3. 面ごとの中心の補題 -/

/-- 辺 `s` の容器の点の座標は `|xᵢ| ≤ s/2`。 -/
theorem abs_le_of_mem_smul_cube {s : ℝ} (hs : 0 ≤ s) {x : E3} (hx : x ∈ s • cube) (i : Fin 3) :
    |x i| ≤ s / 2 := by
  obtain ⟨c, hc, rfl⟩ := hx
  rw [cube_eq] at hc
  have h := hc i
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs]
  nlinarith [abs_nonneg (c i)]

/-- **面ごとの中心の補題。** 面の法線 `β`、`bᵢ = Σₖ Rᵢₖ βₖ`、軸ごとの点 `vᵢ ∈ K` について
`⟨β, g⁻¹ 0⟩ ≤ s/2 · Σ|bᵢ| + Σ bᵢ (R vᵢ)ᵢ`。 -/
theorem face_bound {K : Set E3} {s : ℝ} (hs : 0 ≤ s) (g : Motion) (hin : g '' K ⊆ s • cube)
    (β : Fin 3 → ℝ) (v : Fin 3 → E3) (hv : ∀ i, v i ∈ K) :
    ∑ k, β k * g.symm 0 k ≤ s / 2 * ∑ i, |∑ k, rotMat g i k * β k|
      + ∑ i, (∑ k, rotMat g i k * β k) * ∑ j, rotMat g i j * v i j := by
  have hy : ∑ k, β k * g.symm 0 k
      = ∑ i, -((∑ k, rotMat g i k * β k) * g 0 i) := by
    simp only [symm_zero_coord, mul_neg, sum_neg_distrib, neg_inj, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [hy, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hc : |∑ j, rotMat g i j * v i j + g 0 i| ≤ s / 2 := by
    have := abs_le_of_mem_smul_cube hs (hin ⟨v i, hv i, rfl⟩) i
    rwa [motion_apply_coord] at this
  have h1 := neg_le_abs ((∑ k, rotMat g i k * β k) * (∑ j, rotMat g i j * v i j + g 0 i))
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hc (abs_nonneg (∑ k, rotMat g i k * β k))
  nlinarith

/-! ## 4. ふたの補題 -/

/-- 置き方の行列の行の長さは 1。 -/
theorem rotMat_row_sq (g : Motion) (i : Fin 3) :
    rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2 + rotMat g i 2 ^ 2 = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
    (rotMat_mem_orthogonal g)) i) i
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.transpose_apply,
    Fin.sum_univ_three] at h
  linear_combination h

/-- 置き方の行列の列の長さは 1。 -/
theorem rotMat_col_sq (g : Motion) (k : Fin 3) :
    rotMat g 0 k ^ 2 + rotMat g 1 k ^ 2 + rotMat g 2 k ^ 2 = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
    (rotMat_mem_orthogonal g)) k) k
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.transpose_apply,
    Fin.sum_univ_three] at h
  linear_combination h

/-- ふたの補題の数の部分：`a` が単位で、各軸で `aᵢ uᵢ ≤ −ρ|aᵢ|√(1−aᵢ²) − L/2·aᵢ²` なら
`s/2·Σ|aᵢ| + Σ aᵢ uᵢ < L/2`（`s < 2L`、`L ≤ 17/10·ρ`）。 -/
theorem cap_real {s L ρ : ℝ} (a u : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hL : 0 < L) (hs : s < 2 * L) (hρ : L ≤ 17 / 10 * ρ)
    (hu : ∀ i, a i * u i ≤ -(ρ * (|a i| * √(1 - a i ^ 2))) - L / 2 * a i ^ 2) :
    s / 2 * ∑ i, |a i| + ∑ i, a i * u i < L / 2 := by
  simp only [Fin.sum_univ_three]
  have hcap := cap_ineq (a 0) (a 1) (a 2) ha
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have e0 := abs_nonneg (a 0)
  have e1 := abs_nonneg (a 1)
  have e2 := abs_nonneg (a 2)
  have q0 := sq_abs (a 0)
  have q1 := sq_abs (a 1)
  have q2 := sq_abs (a 2)
  have hS : 1 ≤ |a 0| + |a 1| + |a 2| := by
    nlinarith [mul_nonneg e0 e1, mul_nonneg e1 e2, mul_nonneg e0 e2]
  have hρ0 : 0 ≤ ρ := by linarith
  have hA : s / 2 * (|a 0| + |a 1| + |a 2|) < L * (|a 0| + |a 1| + |a 2|) := by nlinarith
  have hB : L * (|a 0| + |a 1| + |a 2| - 1) ≤ 17 / 10 * ρ * (|a 0| + |a 1| + |a 2| - 1) :=
    mul_le_mul_of_nonneg_right hρ (by linarith)
  have hC := mul_le_mul_of_nonneg_left hcap hρ0
  nlinarith

/-- 内接円の上の点（水平、半径 `inr m`）は角柱の側面の内側。 -/
theorem side_of_circle {m : ℕ} (hm : 3 ≤ m) (A c0 c1 : ℝ) :
    cos A * (-(inr m * c0 / √(c0 ^ 2 + c1 ^ 2))) + sin A * (-(inr m * c1 / √(c0 ^ 2 + c1 ^ 2)))
      ≤ inr m := by
  have hρ := (inr_pos hm).le
  have e : (cos A * c0 + sin A * c1) ^ 2 + (cos A * c1 - sin A * c0) ^ 2 = c0 ^ 2 + c1 ^ 2 := by
    linear_combination (c0 ^ 2 + c1 ^ 2) * sin_sq_add_cos_sq A
  have hw : |cos A * c0 + sin A * c1| ≤ √(c0 ^ 2 + c1 ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (cos A * c1 - sin A * c0)])
  have hlhs : cos A * (-(inr m * c0 / √(c0 ^ 2 + c1 ^ 2)))
      + sin A * (-(inr m * c1 / √(c0 ^ 2 + c1 ^ 2)))
      = (-(inr m * (cos A * c0 + sin A * c1))) / √(c0 ^ 2 + c1 ^ 2) := by ring
  rw [hlhs]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (c0 ^ 2 + c1 ^ 2)) with h | h
  · rw [← h, div_zero]; exact hρ
  · rw [div_le_iff₀ h]
    have := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs (cos A * c0 + sin A * c1)) hw) hρ
    linarith

/-- **ふたの補題。** `s < 2L`・`L ≤ 17/10·ρ` で角柱が辺 `s` の容器に入る置き方 `g` なら、
`τ = ±1` について `τ (g⁻¹ 0)₂ < L/2`（上下の面が中心を内側に置く）。 -/
theorem cap_face {m : ℕ} (hm : 3 ≤ m) {L s : ℝ} (hL : 0 < L) (hs0 : 0 ≤ s) (hs : s < 2 * L)
    (hρ : L ≤ 17 / 10 * inr m) (g : Motion) (hin : g '' prism m L ⊆ s • cube)
    (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) : τ * g.symm 0 2 < L / 2 := by
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have hτa : |τ| = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  -- 軸 i の点：水平は内接円の上、方向は (Rᵢ₀, Rᵢ₁) の逆（σᵢ は τRᵢ₂ の符号）、高さ −τL/2
  let σ : Fin 3 → ℝ := fun i => if 0 ≤ τ * rotMat g i 2 then 1 else -1
  let n : Fin 3 → ℝ := fun i => √(rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2)
  let v : Fin 3 → E3 := fun i =>
    !₂[-(inr m * (σ i * rotMat g i 0) / n i), -(inr m * (σ i * rotMat g i 1) / n i), -(τ * (L / 2))]
  have hσ : ∀ i, σ i * (τ * rotMat g i 2) = |τ * rotMat g i 2| := fun i => by
    simp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hσ2 : ∀ i, σ i ^ 2 = 1 := fun i => by simp only [σ]; split_ifs <;> norm_num
  have hn : ∀ i, (σ i * rotMat g i 0) ^ 2 + (σ i * rotMat g i 1) ^ 2
      = rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2 := fun i => by
    have := hσ2 i; linear_combination (rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2) * this
  have hv : ∀ i, v i ∈ prism m L := fun i => by
    refine ⟨fun k => ?_, ?_⟩
    · have := side_of_circle hm (2 * π * (k : ℕ) / m) (σ i * rotMat g i 0) (σ i * rotMat g i 1)
      rw [hn i] at this
      exact this
    · change |-(τ * (L / 2))| ≤ L / 2
      rw [abs_neg, abs_mul, hτa, one_mul, abs_of_pos (by linarith)]
  have hb := face_bound hs0 g hin ![0, 0, τ] v hv
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add] at hb
  -- (R vᵢ)ᵢ と aᵢ = τ Rᵢ₂
  have hu : ∀ i, rotMat g i 2 * τ * (∑ j, rotMat g i j * v i j)
      ≤ -(inr m * (|rotMat g i 2 * τ| * √(1 - (rotMat g i 2 * τ) ^ 2)))
        - L / 2 * (rotMat g i 2 * τ) ^ 2 := fun i => by
    have hrow := rotMat_row_sq g i
    have hsq : √(1 - (rotMat g i 2 * τ) ^ 2) = n i := by
      show √(1 - (rotMat g i 2 * τ) ^ 2) = √(rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2)
      congr 1; rw [mul_pow, hτ2]; linarith
    have hnn : n i * n i = rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have hdiv : (rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2) / n i = n i := by
      have hn0 : 0 ≤ n i := Real.sqrt_nonneg _
      rcases eq_or_lt_of_le hn0 with h | h
      · rw [← h, div_zero]
      · rw [div_eq_iff h.ne', hnn]
    have hsum : ∑ j, rotMat g i j * v i j
        = -(inr m * σ i * ((rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2) / n i))
          - τ * (L / 2) * rotMat g i 2 := by
      rw [Fin.sum_univ_three]
      change rotMat g i 0 * (-(inr m * (σ i * rotMat g i 0) / n i))
          + rotMat g i 1 * (-(inr m * (σ i * rotMat g i 1) / n i))
          + rotMat g i 2 * (-(τ * (L / 2))) = _
      ring
    rw [hsum, hdiv, hsq, mul_comm (rotMat g i 2) τ, ← hσ i]
    have : (τ * rotMat g i 2) ^ 2 = rotMat g i 2 ^ 2 := by rw [mul_pow, hτ2, one_mul]
    rw [this]
    refine le_of_eq ?_
    linear_combination (-(L / 2) * rotMat g i 2 ^ 2) * hτ2
  have hcol := rotMat_col_sq g 2
  have hcr := cap_real (s := s) (L := L) (ρ := inr m) (fun i => rotMat g i 2 * τ)
    (fun i => ∑ j, rotMat g i j * v i j)
    (by simp only [mul_pow, hτ2, mul_one]; exact hcol) hL hs hρ hu
  simp only [Fin.sum_univ_three] at hcr
  linarith

/-! ## 5. 組み立て：側面の不等式を仮定に、2 個は入らない -/

/-- 側面の不等式（`g⁻¹ 0` が側面の狭義の内側、後の段で箱の木が示す）を仮定に、
`s < 2L`・`L ≤ 17/10·ρ` の角柱 2 個は辺 `s` の立方体に入らない（鏡映込み）。 -/
theorem prism_not_fitsRefl_two_of_side {m : ℕ} (hm : 3 ≤ m) {L s : ℝ} (hL : 0 < L)
    (hs0 : 0 ≤ s) (hs : s < 2 * L) (hρ : L ≤ 17 / 10 * inr m)
    (hside : ∀ g : Motion, g '' prism m L ⊆ s • cube → ∀ k : Fin m,
      cos (2 * π * (k : ℕ) / m) * g.symm 0 0 + sin (2 * π * (k : ℕ) / m) * g.symm 0 1 < inr m) :
    ¬ FitsRefl (prism m L) cube 2 s := by
  refine not_fitsWith_two_of_centre fun g _ hin => zero_mem_interior_image g ?_
  refine mem_interior_prism (hside g hin) (abs_lt.2 ⟨?_, ?_⟩)
  · have := cap_face hm hL hs0 hs hρ g hin (-1) (Or.inr rfl)
    linarith
  · have := cap_face hm hL hs0 hs hρ g hin 1 (Or.inl rfl)
    linarith

/-- 同じく、回転＋並進だけでも入らない。 -/
theorem prism_not_fits_two_of_side {m : ℕ} (hm : 3 ≤ m) {L s : ℝ} (hL : 0 < L)
    (hs0 : 0 ≤ s) (hs : s < 2 * L) (hρ : L ≤ 17 / 10 * inr m)
    (hside : ∀ g : Motion, g '' prism m L ⊆ s • cube → ∀ k : Fin m,
      cos (2 * π * (k : ℕ) / m) * g.symm 0 0 + sin (2 * π * (k : ℕ) / m) * g.symm 0 1 < inr m) :
    ¬ Fits (prism m L) cube 2 s :=
  fun h => prism_not_fitsRefl_two_of_side hm hL hs0 hs hρ hside h.fitsRefl

/-! ## 6. pr5 への当てはめ -/

/-- 正五角形（辺 1）の内接円の半径は `10/17` 以上（`L = 1 ≤ 17/10·ρ` に使う。ρ ≈ 0.688）。 -/
theorem inr_five_ge : (10 : ℝ) / 17 ≤ inr 5 := by
  have h3 : 3 ≤ 5 := by norm_num
  have hs := sin_pi_div_pos h3
  rw [← circR_mul_cos h3, circR]
  have e : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [e] at hs ⊢
  have hsq := sin_sq_add_cos_sq (π / 5)
  rw [cos_pi_div_five] at hsq ⊢
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 2 ≤ √5 := by nlinarith [Real.sqrt_nonneg 5]
  have hle : sin (π / 5) ≤ 17 * (1 + √5) / 80 := by
    nlinarith [mul_pos hs (by positivity : (0 : ℝ) < 17 * (1 + √5) / 80)]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  nlinarith

/-- pr5 の下界を側面だけに減らしたもの：辺 `s < 2` の立方体で、側面の不等式（後の段で箱の木が示す）
が成り立てば、正五角柱（高さ 1）2 個は入らない（鏡映込み）。 -/
theorem pr5_not_fitsRefl_of_side {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2)
    (hside : ∀ g : Motion, g '' prism 5 1 ⊆ s • cube → ∀ k : Fin 5,
      cos (2 * π * (k : ℕ) / (5 : ℕ)) * g.symm 0 0 + sin (2 * π * (k : ℕ) / (5 : ℕ)) * g.symm 0 1
        < inr 5) :
    ¬ FitsRefl (prism 5 1) cube 2 s :=
  prism_not_fitsRefl_two_of_side (by norm_num) one_pos hs0 (by linarith)
    (by linarith [inr_five_ge]) hside

end

end PackLean.NS5L
