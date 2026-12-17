import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The support slack of a crosspolytope controls the error in rounding a
    unit direction to the closest sign diagonal. -/
namespace PackLean.P4

open scoped BigOperators InnerProductSpace

/-- A unit direction with coordinate supports at most `1+δ` can be rounded
    to a unit sign diagonal with squared error at most `2δ`. The integer
    row is returned for subsequent Hadamard rounding. -/
theorem near_sign_rounding {d : ℕ} (hd : 0 < d)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcap : ∀ j : Fin d, Real.sqrt (d : ℝ) * |u.ofLp j| ≤ 1 + δ) :
    ∃ (s : Fin d → ℤ) (f : EuclideanSpace ℝ (Fin d)),
      (∀ j, s j = 1 ∨ s j = -1) ∧
      (∀ j, f.ofLp j = (Real.sqrt (d : ℝ))⁻¹ * (s j : ℝ)) ∧
      ‖f‖ = 1 ∧ ‖f - u‖ ≤ Real.sqrt (2 * δ) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let a := Real.sqrt (d : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr hdR
  have haSq : a ^ 2 = (d : ℝ) := Real.sq_sqrt hdR.le
  let s : Fin d → ℤ := fun j => if 0 ≤ u.ofLp j then 1 else -1
  let f : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => a⁻¹ * (s j : ℝ))
  have hs (j : Fin d) : s j = 1 ∨ s j = -1 := by
    unfold s
    split <;> simp
  have hf (j : Fin d) : f.ofLp j = a⁻¹ * (s j : ℝ) := rfl
  have hsignprod (j : Fin d) : (s j : ℝ) * u.ofLp j = |u.ofLp j| := by
    unfold s
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (lt_of_not_ge h)]
  have hfsq (j : Fin d) : f.ofLp j ^ 2 = (d : ℝ)⁻¹ := by
    rw [hf, mul_pow, inv_pow, haSq]
    rcases hs j with h | h <;> rw [h] <;> norm_num
  have hNormSq : ‖f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j : Fin d, f.ofLp j ^ 2) = 1
    simp [hfsq, hdR.ne']
  have hfnorm : ‖f‖ = 1 := by
    apply le_antisymm
    · apply (sq_le_sq₀ (norm_nonneg f) zero_le_one).1
      norm_num [hNormSq]
    · apply (sq_le_sq₀ zero_le_one (norm_nonneg f)).1
      norm_num [hNormSq]
  have hproj : inner ℝ f u = a⁻¹ * (∑ j : Fin d, |u.ofLp j|) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hf, ← hsignprod j]
    ring
  have hlim (j : Fin d) : |u.ofLp j| ≤ (1 + δ) / a := by
    apply (le_div_iff₀ ha).2
    simpa [a, mul_comm] using hcap j
  have hsumcap : 1 ≤ ((1 + δ) / a) * (∑ j : Fin d, |u.ofLp j|) := by
    calc
      (1 : ℝ) = ∑ j : Fin d, u.ofLp j ^ 2 := by
        simpa [hu] using EuclideanSpace.real_norm_sq_eq u
      _ ≤ ∑ j : Fin d, ((1 + δ) / a) * |u.ofLp j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs (u.ofLp j), pow_two]
        exact mul_le_mul_of_nonneg_right (hlim j) (abs_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have hDotMul : 1 ≤ (1 + δ) * inner ℝ f u := by
    rw [hproj, ← mul_assoc, ← div_eq_mul_inv]
    exact hsumcap
  have hDotLe : inner ℝ f u ≤ 1 := by
    simpa [hfnorm, hu] using real_inner_le_norm f u
  have hMul : δ * inner ℝ f u ≤ δ := by
    simpa using mul_le_mul_of_nonneg_left hDotLe hδ
  refine ⟨s, f, hs, hf, hfnorm, Real.le_sqrt_of_sq_le ?_⟩
  rw [norm_sub_sq_real, hfnorm, hu, one_pow]
  nlinarith

#print axioms near_sign_rounding

end PackLean.P4
