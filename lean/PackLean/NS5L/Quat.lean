import PackLean.NS5L.TreeSound

/-!
# NS5L 段 5：四元数の積と回転の行列（実数、2026-12-05）

設計 `plan/NS5L_design.md` 22 節。pr3l3 の近傍の葉 N を像の座標へ移す（L8・L9）ための最小の部品。
四元数は `Fin 4 → ℝ`（`(w, x, y, z)`）。`qM q` は正規化しない回転の行列（`Core.rqTerms`・`QuadSem.rqList` と
同じ式）、`qN q = |q|²`。回転は `qM q / qN q`。

* `qM_mul`：`qM (p ⊗ q) = qM p * qM q`、`qN_mul`。
* 共役で消す 3 本：`p ⊗ (p̄ ⊗ q) = |p|² q`、`p̄ ⊗ (p ⊗ q) = |p|² q`、`(q ⊗ p) ⊗ p̄ = |p|² q`。
-/

namespace PackLean.NS5L

open PackLean.Formal
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3)

noncomputable section

/-- Hamilton の積。 -/
def qm (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- 共役。 -/
def qc (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![p 0, -p 1, -p 2, -p 3]

/-- `|q|²`。 -/
def qN (p : Fin 4 → ℝ) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

/-- 正規化しない回転の行列。 -/
def qM (p : Fin 4 → ℝ) : M3 :=
  !![p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2, 2 * (p 1 * p 2 - p 0 * p 3), 2 * (p 1 * p 3 + p 0 * p 2);
     2 * (p 1 * p 2 + p 0 * p 3), p 0 ^ 2 + p 2 ^ 2 - p 1 ^ 2 - p 3 ^ 2, 2 * (p 2 * p 3 - p 0 * p 1);
     2 * (p 1 * p 3 - p 0 * p 2), 2 * (p 2 * p 3 + p 0 * p 1), p 0 ^ 2 + p 3 ^ 2 - p 1 ^ 2 - p 2 ^ 2]

theorem qm_0 (p q : Fin 4 → ℝ) : qm p q 0 = p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3 := rfl
theorem qm_1 (p q : Fin 4 → ℝ) : qm p q 1 = p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2 := rfl
theorem qm_2 (p q : Fin 4 → ℝ) : qm p q 2 = p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1 := rfl
theorem qm_3 (p q : Fin 4 → ℝ) : qm p q 3 = p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0 := rfl

theorem qc_0 (p : Fin 4 → ℝ) : qc p 0 = p 0 := rfl
theorem qc_1 (p : Fin 4 → ℝ) : qc p 1 = -p 1 := rfl
theorem qc_2 (p : Fin 4 → ℝ) : qc p 2 = -p 2 := rfl
theorem qc_3 (p : Fin 4 → ℝ) : qc p 3 = -p 3 := rfl

theorem q_ext {p q : Fin 4 → ℝ} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) :
    p = q := by
  funext a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem qM_eq_quadE (p : Fin 4 → ℝ) (i j : Fin 3) : qM p i j = quadE p (rqTerms i j) := by
  fin_cases i <;> fin_cases j <;> simp [qM, rqTerms, rqTermsN, quadE] <;> ring

theorem qN_eq_quadE (p : Fin 4 → ℝ) : qN p = quadE p nTerms := by
  rw [quadE_nTerms]; rfl

theorem qN_mul (p q : Fin 4 → ℝ) : qN (qm p q) = qN p * qN q := by
  simp only [qN, qm_0, qm_1, qm_2, qm_3]; ring

theorem qM_mul (p q : Fin 4 → ℝ) : qM (qm p q) = qM p * qM q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qM, Matrix.mul_apply, Fin.sum_univ_three, qm_0, qm_1, qm_2, qm_3] <;> ring

theorem qN_smul (c : ℝ) (p : Fin 4 → ℝ) : qN (c • p) = c ^ 2 * qN p := by
  simp only [qN, Pi.smul_apply, smul_eq_mul]; ring

theorem qM_smul (c : ℝ) (p : Fin 4 → ℝ) (i j : Fin 3) : qM (c • p) i j = c ^ 2 * qM p i j := by
  fin_cases i <;> fin_cases j <;> simp [qM] <;> ring

theorem qm_smul_right (c : ℝ) (p q : Fin 4 → ℝ) : qm p (c • q) = c • qm p q := by
  apply q_ext <;> simp only [qm_0, qm_1, qm_2, qm_3, Pi.smul_apply, smul_eq_mul] <;> ring

theorem qm_smul_left (c : ℝ) (p q : Fin 4 → ℝ) : qm (c • p) q = c • qm p q := by
  apply q_ext <;> simp only [qm_0, qm_1, qm_2, qm_3, Pi.smul_apply, smul_eq_mul] <;> ring

/-- `p ⊗ (p̄ ⊗ q) = |p|² q`。 -/
theorem qm_conj_cancel (p q : Fin 4 → ℝ) : qm p (qm (qc p) q) = qN p • q := by
  apply q_ext <;>
    simp only [qm_0, qm_1, qm_2, qm_3, qc_0, qc_1, qc_2, qc_3, Pi.smul_apply, smul_eq_mul, qN] <;> ring

/-- `p̄ ⊗ (p ⊗ q) = |p|² q`。 -/
theorem qm_conj_cancel' (p q : Fin 4 → ℝ) : qm (qc p) (qm p q) = qN p • q := by
  apply q_ext <;>
    simp only [qm_0, qm_1, qm_2, qm_3, qc_0, qc_1, qc_2, qc_3, Pi.smul_apply, smul_eq_mul, qN] <;> ring

/-- `(q ⊗ p) ⊗ p̄ = |p|² q`。 -/
theorem qm_conj_cancel_right (p q : Fin 4 → ℝ) : qm (qm q p) (qc p) = qN p • q := by
  apply q_ext <;>
    simp only [qm_0, qm_1, qm_2, qm_3, qc_0, qc_1, qc_2, qc_3, Pi.smul_apply, smul_eq_mul, qN] <;> ring

end

end PackLean.NS5L
