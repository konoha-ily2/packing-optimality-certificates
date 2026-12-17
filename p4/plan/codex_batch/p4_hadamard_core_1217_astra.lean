import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The algebraic Hadamard core of P4/LB1. This file makes no assertion about
the geometry of a simplex, the existence of a packing, or the concrete bound. -/

namespace P4HadamardCore

open scoped BigOperators Matrix

abbrev SignRows (d : ℕ) := Matrix (Fin (d + 1)) (Fin d) ℤ
abbrev Square (d : ℕ) := Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ

def AllSigns {d : ℕ} (A : SignRows d) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

def SimplexDots {d : ℕ} (A : SignRows d) : Prop :=
  ∀ i k, i ≠ k → ∑ j : Fin d, A i j * A k j = -1

def augment {d : ℕ} (A : SignRows d) : Square d :=
  fun i => Fin.cases 1 (A i)

@[simp] theorem augment_zero {d : ℕ} (A : SignRows d) (i : Fin (d + 1)) :
    augment A i 0 = 1 := by simp [augment]

@[simp] theorem augment_succ {d : ℕ} (A : SignRows d) (i : Fin (d + 1)) (j : Fin d) :
    augment A i j.succ = A i j := by simp [augment]

theorem gram_augment {d : ℕ} (A : SignRows d) (i k : Fin (d + 1)) :
    (augment A * (augment A)ᴴ) i k = 1 + ∑ j : Fin d, A i j * A k j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

private theorem sq_of_sign {x : ℤ} (h : x = 1 ∨ x = -1) :
    x * x = 1 := by rcases h with h | h <;> rw [h] <;> norm_num

theorem augment_isHadamard_iff {d : ℕ} (A : SignRows d) (hA : AllSigns A) :
    (augment A).IsHadamard ↔ SimplexDots A := by
  constructor
  · intro H i k hik
    have hh := congrFun (congrFun H.mul_conjTranspose i) k
    rw [gram_augment] at hh
    simp [Matrix.smul_apply, hik] at hh
    linarith
  · intro hd
    apply Matrix.IsHadamard.of_mul_conjTranspose
    · intro i j
      apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
      exact Fin.cases (by simp) (fun j => by simpa using hA i j) j
    · ext i k
      rw [gram_augment]
      by_cases hik : i = k
      · subst k
        have hsq (j : Fin d) := sq_of_sign (hA i j)
        simp [hsq, Matrix.smul_apply, add_comm]
      · simp [hd i k hik, Matrix.smul_apply, hik]
    · apply IsRegular.of_ne_zero
      simp only [Fintype.card_fin]
      exact_mod_cast Nat.succ_ne_zero d

/-- Normalize an arbitrary Hadamard matrix by multiplying each row by its
own first entry, then delete its all-ones first column. -/
def normalizedTail {d : ℕ} (M : Square d) : SignRows d :=
  fun i j => M i 0 * M i j.succ

theorem hadamard_to_sign_rows {d : ℕ} {M : Square d} (hM : M.IsHadamard) :
    AllSigns (normalizedTail M) ∧ SimplexDots (normalizedTail M) := by
  have hs (i j) := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hM.apply_mem i j)
  constructor
  · intro i j
    unfold normalizedTail
    rcases hs i 0 with h0 | h0 <;> rcases hs i j.succ with h1 | h1 <;>
      rw [h0, h1] <;> norm_num
  · intro i k hik
    have hgram := congrFun (congrFun hM.mul_conjTranspose i) k
    have hold : M i 0 * M k 0 + ∑ j : Fin d, M i j.succ * M k j.succ = 0 := by
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ, hik]
        using hgram
    have htail : ∑ j : Fin d, M i j.succ * M k j.succ = -(M i 0 * M k 0) := by
      linarith
    calc
      _ = (M i 0 * M k 0) * ∑ j : Fin d, M i j.succ * M k j.succ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold normalizedTail
        ring
      _ = -( (M i 0 * M i 0) * (M k 0 * M k 0)) := by rw [htail]; ring
      _ = -1 := by rw [sq_of_sign (hs i 0), sq_of_sign (hs k 0)]; norm_num

theorem exists_hadamard_iff_simplex_sign_rows (d : ℕ) :
    (∃ M : Square d, M.IsHadamard) ↔ ∃ A : SignRows d, AllSigns A ∧ SimplexDots A := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨normalizedTail M, hadamard_to_sign_rows hM⟩
  · rintro ⟨A, hA, hd⟩
    exact ⟨augment A, (augment_isHadamard_iff A hA).mpr hd⟩

theorem simplex_sign_rows_four_dvd {d : ℕ} {A : SignRows d} (hd : 2 ≤ d)
    (hA : AllSigns A) (hD : SimplexDots A) : 4 ∣ d + 1 := by
  have hH := (augment_isHadamard_iff A hA).mpr hD
  simpa only [Fintype.card_fin] using
    hH.four_dvd_card (by simp only [Fintype.card_fin]; omega)

/-- An integer-valued dot product normalized by d cannot miss the target
by less than its lattice spacing. -/
theorem strict_gap_recovers_dot {d : ℕ} (hd : 0 < d) {z : ℤ}
    (h : |(z : ℝ) / (d : ℝ) - (-1 : ℝ) / (d : ℝ)| < 1 / (d : ℝ)) : z = -1 := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← sub_div, abs_div, abs_of_pos hp, div_lt_div_iff_of_pos_right hp] at h
  have hh := abs_lt.mp h
  have hlow : (-2 : ℝ) < z := by linarith [hh.1]
  have hhigh : (z : ℝ) < 0 := by linarith [hh.2]
  have hlow' : (-2 : ℤ) < z := by exact_mod_cast hlow
  have hhigh' : z < (0 : ℤ) := by exact_mod_cast hhigh
  omega

theorem exists_hadamard_of_approx_dots {d : ℕ} (hd : 0 < d) {A : SignRows d}
    (hA : AllSigns A)
    (h : ∀ i k, i ≠ k →
      |((∑ j : Fin d, A i j * A k j : ℤ) : ℝ) / (d : ℝ) -
          (-1 : ℝ) / (d : ℝ)| < 1 / (d : ℝ)) :
    ∃ M : Square d, M.IsHadamard := by
  refine (exists_hadamard_iff_simplex_sign_rows d).mpr ⟨A, hA, ?_⟩
  intro i k hik
  exact strict_gap_recovers_dot hd (h i k hik)

#print axioms gram_augment
#print axioms augment_isHadamard_iff
#print axioms hadamard_to_sign_rows
#print axioms exists_hadamard_iff_simplex_sign_rows
#print axioms simplex_sign_rows_four_dvd
#print axioms strict_gap_recovers_dot
#print axioms exists_hadamard_of_approx_dots

end P4HadamardCore
