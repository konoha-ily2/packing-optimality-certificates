import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! Boundary rigidity for finite convex combinations of points of the unit ball.
This is independent of the simplex flag-cell decomposition. -/
namespace P4SimplexBoundary
open scoped BigOperators InnerProductSpace

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_barycenter_le_one (v : I → E) (w : I → ℝ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ‖∑ i, w i • v i‖ ≤ 1 := by
  calc
    _ ≤ ∑ i, ‖w i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i := by
      exact Finset.sum_le_sum (fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
        simpa using mul_le_mul_of_nonneg_left (hv i) (hw i))
    _ = _ := hs

theorem unit_barycenter_eq_positive_vertex (v : I → E) (w : I → ℝ) (x : E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : x = ∑ i, w i • v i) (hn : ‖x‖ = 1) {j : I} (hj : 0 < w j) :
    x = v j := by
  have hb (i : I) : ⟪x, v i⟫_ℝ ≤ 1 := by
    have hi := real_inner_le_norm x (v i)
    simpa [hn] using hi.trans (by simpa [hn] using hv i)
  have ht : (∑ i, w i * ⟪x, v i⟫_ℝ) = 1 := by
    calc
      _ = ⟪x, ∑ i, w i • v i⟫_ℝ := by simp only [inner_sum, real_inner_smul_right]
      _ = 1 := by rw [← hx, real_inner_self_eq_norm_sq, hn]; norm_num
  have hD : (∑ i, w i * (1 - ⟪x, v i⟫_ℝ)) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hs, ht, sub_self]
  have hNon (i : I) : 0 ≤ w i * (1 - ⟪x, v i⟫_ℝ) :=
    mul_nonneg (hw i) (sub_nonneg.mpr (hb i))
  have hJ : w j * (1 - ⟪x, v j⟫_ℝ) ≤ 0 := by
    rw [← hD]
    exact Finset.single_le_sum (f := fun i => w i * (1 - ⟪x, v i⟫_ℝ))
      (fun i _ => hNon i) (Finset.mem_univ j)
  have hi : ⟪x, v j⟫_ℝ = 1 := by nlinarith [hNon j]
  have hNorm : ‖x - v j‖ ^ 2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real, hn, hi]
    have hUpper := mul_nonneg (sub_nonneg.mpr (hv j)) (show 0 ≤ 1 + ‖v j‖ by positivity)
    nlinarith [hUpper]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - v j)]))

theorem unit_barycenter_is_vertex (v : I → E) (w : I → ℝ) (x : E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : x = ∑ i, w i • v i) (hn : ‖x‖ = 1) : ∃ j, x = v j := by
  by_contra! hf
  have hz (i : I) : w i = 0 := by
    by_contra h
    exact hf i (unit_barycenter_eq_positive_vertex v w x hv hw hs hx hn
      (lt_of_le_of_ne (hw i) (Ne.symm h)))
  simp [hz] at hs

/-- At the critical separation, both support distances equal the insphere radius
and the unit separator is forced to be the line of centers. -/
theorem critical_unit_separator {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r a b : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b)
    (hs : a + b ≤ ⟪u, (2 * r) • v⟫_ℝ) :
    u = v ∧ a = r ∧ b = r := by
  have hi : ⟪u, v⟫_ℝ ≤ 1 := by simpa [hu, hv] using real_inner_le_norm u v
  rw [real_inner_smul_right] at hs
  have hhi : ⟪u, v⟫_ℝ = 1 := by
    by_contra hn
    have hlt := lt_of_le_of_ne hi hn
    have hh := mul_lt_mul_of_pos_left hlt (show 0 < 2 * r by positivity)
    linarith
  rw [hhi, mul_one] at hs
  refine ⟨?_, by linarith, by linarith⟩
  have hNorm : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hv, hhi]; norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - v)]))

#print axioms critical_unit_separator
#print axioms norm_barycenter_le_one
#print axioms unit_barycenter_eq_positive_vertex
#print axioms unit_barycenter_is_vertex
end P4SimplexBoundary
