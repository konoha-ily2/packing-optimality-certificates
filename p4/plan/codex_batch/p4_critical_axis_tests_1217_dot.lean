import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace P4CriticalSigns
open scoped BigOperators InnerProductSpace
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A unit direction whose support at every signed axis vertex is at most one
must be a sign diagonal. -/
theorem critical_axis_tests_force_abs {d : ℕ} (hd : 0 < d) (u : Vec d)
    (hu : ‖u‖ = 1) (ht : ∀ i, |⟪u, EuclideanSpace.single i (Real.sqrt (d : ℝ))⟫_ℝ| ≤ 1) :
    ∀ i, |u.ofLp i| = (Real.sqrt (d : ℝ))⁻¹ := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let a := Real.sqrt (d : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr hdR
  have hasq : a ^ 2 = (d : ℝ) := Real.sq_sqrt hdR.le
  have hlim (i : Fin d) : |u.ofLp i| ≤ a⁻¹ := by
    have h := ht i
    rw [EuclideanSpace.inner_single_right] at h
    change |a * u.ofLp i| ≤ 1 at h
    rw [abs_mul, abs_of_pos ha] at h
    rw [← one_div a, le_div_iff₀ ha]; rwa [mul_comm]
  have hsq (i : Fin d) : u.ofLp i ^ 2 ≤ (d : ℝ)⁻¹ := by
    have h := (sq_le_sq₀ (abs_nonneg (u.ofLp i)) (inv_nonneg.mpr ha.le)).2 (hlim i)
    rw [sq_abs, inv_pow, hasq] at h
    exact h
  have hsum : ∑ i : Fin d, u.ofLp i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu]
    norm_num
  have hc : (∑ _i : Fin d, (d : ℝ)⁻¹) = 1 := by
    simp [ne_of_gt hdR]
  have hz : (∑ i : Fin d, ((d : ℝ)⁻¹ - u.ofLp i ^ 2)) = 0 := by
    rw [Finset.sum_sub_distrib, hc, hsum, sub_self]
  intro j
  have h := Finset.single_le_sum (f := fun i : Fin d => (d : ℝ)⁻¹ - u.ofLp i ^ 2)
    (fun i _ => sub_nonneg.mpr (hsq i)) (Finset.mem_univ j)
  rw [hz] at h
  apply le_antisymm (hlim j)
  apply (sq_le_sq₀ (inv_nonneg.mpr ha.le) (abs_nonneg (u.ofLp j))).1
  rw [sq_abs, inv_pow, hasq]
  linarith

theorem critical_axis_tests_force_sign {d : ℕ} (hd : 0 < d) (u : Vec d)
    (hu : ‖u‖ = 1) (ht : ∀ i, |⟪u, EuclideanSpace.single i (Real.sqrt (d : ℝ))⟫_ℝ| ≤ 1) :
    ∃ s : Fin d → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, u.ofLp i = (Real.sqrt (d : ℝ))⁻¹ * (s i : ℝ) := by
  let s : Fin d → ℤ := fun i => if 0 ≤ u.ofLp i then 1 else -1
  refine ⟨s, ?_, ?_⟩
  · intro i
    unfold s
    split <;> simp
  · intro i
    have h := critical_axis_tests_force_abs hd u hu ht i
    unfold s
    split
    · next hp => simpa [abs_of_nonneg hp] using h
    · next hp =>
      rw [abs_of_neg (lt_of_not_ge hp)] at h
      push_cast
      linarith

#print axioms critical_axis_tests_force_abs
#print axioms critical_axis_tests_force_sign
end P4CriticalSigns
