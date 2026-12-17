import PackLean.TS1.CapKappa
import PackLean.NS5L.Anti

/-!
# TS1e 段 2 (a)：ふたの補題を最良の定数 `κ = 1 + 1/√2` で（2026-12-07）

設計 `plan/TS1_theory_map.md` 18 節「やっていないこと」1 の (b)、19 節。

`NS5L.cap_real`・`NS5L.cap_face_disc`（仮定 `L ≤ 17/10·ρ`）と同じ示し方で、`cap_ineq` を
`TS1.capK_ineq` に替えたもの。NS5L のファイルは触らない（証明の前半は `cap_face_disc` の写し）。

* `cap_real_k`：`a` が単位で、各軸で `aᵢ uᵢ ≤ −ρ|aᵢ|√(1−aᵢ²) − L/2·aᵢ²` なら
  `s/2·Σ|aᵢ| + Σ aᵢ uᵢ < L/2`（`s < 2L`、`L ≤ κρ`）。
* `cap_face_disc_k`：駒が高さ `±L/2` に半径 `ρ` の円板を含めば、`s < 2L`・`L ≤ κρ` で入る置き方 `g`
  について `τ (g⁻¹ 0)₂ < L/2`。
* `k1705_le`：`341/200 ≤ κ`。
-/

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L Finset
open PackLean.NS5L.Core
open scoped Matrix Pointwise

noncomputable section

/-- `341/200 ≤ 1 + 1/√2`（`√2 ≤ 200/141`）。 -/
theorem k1705_le : (341 / 200 : ℝ) ≤ 1 + 1 / √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 ≤ 200 / 141 := by
    rw [show (200 / 141 : ℝ) = √((200 / 141) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have : (141 / 200 : ℝ) ≤ 1 / √2 := by
    rw [le_div_iff₀ h2]; linarith
  linarith

/-- ふたの補題の数の部分（定数 `κ`）。 -/
theorem cap_real_k {s L ρ : ℝ} (a u : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hρ0 : 0 ≤ ρ) (hs : s < 2 * L) (hρ : L ≤ (1 + 1 / √2) * ρ)
    (hu : ∀ i, a i * u i ≤ -(ρ * (|a i| * √(1 - a i ^ 2))) - L / 2 * a i ^ 2) :
    s / 2 * ∑ i, |a i| + ∑ i, a i * u i < L / 2 := by
  simp only [Fin.sum_univ_three]
  have hcap := capK_ineq (a 0) (a 1) (a 2) ha
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 + 1 / √2 := ⟨_, rfl⟩
  rw [← hk] at hcap hρ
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
  have hA : s / 2 * (|a 0| + |a 1| + |a 2|) < L * (|a 0| + |a 1| + |a 2|) := by nlinarith
  have hB : L * (|a 0| + |a 1| + |a 2| - 1)
      ≤ k * ρ * (|a 0| + |a 1| + |a 2| - 1) :=
    mul_le_mul_of_nonneg_right hρ (by linarith)
  have hC := mul_le_mul_of_nonneg_left hcap hρ0
  have hBC : k * ρ * (|a 0| + |a 1| + |a 2| - 1)
      = ρ * (k * (|a 0| + |a 1| + |a 2| - 1)) := by ring
  have hL2 : L / 2 * a 0 ^ 2 + L / 2 * a 1 ^ 2 + L / 2 * a 2 ^ 2 = L / 2 := by
    rw [← mul_add, ← mul_add, ha, mul_one]
  have hD : ρ * (|a 0| * √(1 - a 0 ^ 2) + |a 1| * √(1 - a 1 ^ 2) + |a 2| * √(1 - a 2 ^ 2))
      = ρ * (|a 0| * √(1 - a 0 ^ 2)) + ρ * (|a 1| * √(1 - a 1 ^ 2))
        + ρ * (|a 2| * √(1 - a 2 ^ 2)) := by ring
  have hE : L * (|a 0| + |a 1| + |a 2| - 1) = L * (|a 0| + |a 1| + |a 2|) - L := by ring
  linarith

/-- **ふたの補題（円板の形、定数 `κ = 1 + 1/√2`）。** 駒が高さ `±L/2` に半径 `ρ` の円板を含めば、
`s < 2L`・`L ≤ κρ` で入る置き方 `g` について `τ (g⁻¹ 0)₂ < L/2`。 -/
theorem cap_face_disc_k {K : Set E3} {ρ L s : ℝ} (hρ0 : 0 ≤ ρ) (hs0 : 0 ≤ s)
    (hs : s < 2 * L) (hρ : L ≤ (1 + 1 / √2) * ρ)
    (hdisc : ∀ a b τ : ℝ, a ^ 2 + b ^ 2 ≤ ρ ^ 2 → (τ = 1 ∨ τ = -1) →
      (WithLp.toLp 2 ![a, b, τ * (L / 2)] : E3) ∈ K)
    (g : Motion) (hin : g '' K ⊆ s • cube) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) :
    τ * g.symm 0 2 < L / 2 := by
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  let σ : Fin 3 → ℝ := fun i => if 0 ≤ τ * rotMat g i 2 then 1 else -1
  let n : Fin 3 → ℝ := fun i => √(rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2)
  let v : Fin 3 → E3 := fun i => WithLp.toLp 2
    ![-(ρ * (σ i * rotMat g i 0) / n i), -(ρ * (σ i * rotMat g i 1) / n i), (-τ) * (L / 2)]
  have hσ : ∀ i, σ i * (τ * rotMat g i 2) = |τ * rotMat g i 2| := fun i => by
    simp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hσ2 : ∀ i, σ i ^ 2 = 1 := fun i => by simp only [σ]; split_ifs <;> norm_num
  have hv : ∀ i, v i ∈ K := fun i => by
    refine hdisc _ _ (-τ) ?_ (by rcases hτ with h | h <;> rw [h] <;> norm_num)
    have hn0 : 0 ≤ n i := Real.sqrt_nonneg _
    have hnn : n i ^ 2 = rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2 := Real.sq_sqrt (by positivity)
    rcases eq_or_lt_of_le hn0 with h | h
    · rw [← h]; simp; positivity
    · rw [neg_sq, neg_sq, div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
      refine le_of_eq ?_
      linear_combination (ρ ^ 2 * (rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2)) * hσ2 i - ρ ^ 2 * hnn
  have hb := face_bound hs0 g hin ![0, 0, τ] v hv
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add] at hb
  have hu : ∀ i, rotMat g i 2 * τ * (∑ j, rotMat g i j * v i j)
      ≤ -(ρ * (|rotMat g i 2 * τ| * √(1 - (rotMat g i 2 * τ) ^ 2)))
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
        = -(ρ * σ i * ((rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2) / n i))
          - τ * (L / 2) * rotMat g i 2 := by
      rw [Fin.sum_univ_three]
      change rotMat g i 0 * (-(ρ * (σ i * rotMat g i 0) / n i))
          + rotMat g i 1 * (-(ρ * (σ i * rotMat g i 1) / n i))
          + rotMat g i 2 * ((-τ) * (L / 2)) = _
      ring
    rw [hsum, hdiv, hsq, mul_comm (rotMat g i 2) τ, ← hσ i]
    have : (τ * rotMat g i 2) ^ 2 = rotMat g i 2 ^ 2 := by rw [mul_pow, hτ2, one_mul]
    rw [this]
    refine le_of_eq ?_
    linear_combination (-(L / 2) * rotMat g i 2 ^ 2) * hτ2
  have hcol := rotMat_col_sq g 2
  have hcr := cap_real_k (s := s) (L := L) (ρ := ρ) (fun i => rotMat g i 2 * τ)
    (fun i => ∑ j, rotMat g i j * v i j)
    (by simp only [mul_pow, hτ2, mul_one]; exact hcol) hρ0 hs hρ hu
  simp only [Fin.sum_univ_three] at hcr
  linarith

end

#print axioms cap_face_disc_k

end PackLean.TS1
