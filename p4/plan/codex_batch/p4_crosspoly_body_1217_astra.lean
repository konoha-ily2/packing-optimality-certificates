import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! LB1 stage 5l: the Euclidean inball and axis endpoints of the
normalized crosspolytope. This file does not assert a packing bound. -/

namespace P4CrosspolyBody

open scoped BigOperators

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def l1 {d : ℕ} (x : Vec d) : ℝ :=
  ∑ j : Fin d, |x.ofLp j|

noncomputable def body (d : ℕ) : Set (Vec d) :=
  {x | l1 x ≤ Real.sqrt (d : ℝ)}

theorem l1_le_norm {d : ℕ} (x : Vec d) :
    l1 x ≤ Real.sqrt (d : ℝ) * ‖x‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun j => |x.ofLp j|) (fun _ => (1 : ℝ))
  have hs : (l1 x)^2 ≤ (d : ℝ) * ‖x‖^2 := by
    simpa [l1, sq_abs, EuclideanSpace.real_norm_sq_eq, mul_comm] using hcs
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun j _ => abs_nonneg (x.ofLp j)))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ))]
  exact hs

theorem closedBall_subset (d : ℕ) : Metric.closedBall (0 : Vec d) 1 ⊆ body d := by
  intro x hx
  change l1 x ≤ Real.sqrt (d : ℝ)
  calc
    _ ≤ Real.sqrt (d : ℝ) * ‖x‖ := l1_le_norm x
    _ ≤ Real.sqrt (d : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall] using hx)
        (Real.sqrt_nonneg _)
    _ = _ := mul_one _

noncomputable def axis {d : ℕ} (j : Fin d) (r : ℝ) : Vec d :=
  EuclideanSpace.single j r

theorem l1_axis {d : ℕ} (j : Fin d) (r : ℝ) : l1 (axis j r) = |r| := by
  classical
  unfold l1 axis
  simp [EuclideanSpace.single, PiLp.single_apply, apply_ite abs]

theorem axis_mem {d : ℕ} (j : Fin d) (r : ℝ) (hr : |r| ≤ Real.sqrt (d : ℝ)) :
    axis j r ∈ body d := by
  simpa only [body, Set.mem_ofPred_eq, l1_axis] using hr

theorem positive_axis_mem {d : ℕ} (j : Fin d) :
    axis j (Real.sqrt (d : ℝ)) ∈ body d :=
  axis_mem _ _ (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])

theorem negative_axis_mem {d : ℕ} (j : Fin d) :
    axis j (-Real.sqrt (d : ℝ)) ∈ body d :=
  axis_mem _ _ (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)])

theorem convex_body (d : ℕ) : Convex ℝ (body d) := by
  intro x hx y hy a b ha hb hab
  change l1 x ≤ _ at hx
  change l1 y ≤ _ at hy
  change (∑ j : Fin d, |a * x.ofLp j + b * y.ofLp j|) ≤ _
  calc
    _ ≤ ∑ j : Fin d, (a * |x.ofLp j| + b * |y.ofLp j|) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x.ofLp j) (b * y.ofLp j)
    _ = a * l1 x + b * l1 y := by simp [l1, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * Real.sqrt (d : ℝ) + b * Real.sqrt (d : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem openBall_subset_interior (d : ℕ) :
    Metric.ball (0 : Vec d) 1 ⊆ interior (body d) :=
  interior_maximal (Metric.ball_subset_closedBall.trans (closedBall_subset d))
    Metric.isOpen_ball

theorem interior_nonempty (d : ℕ) : (interior (body d)).Nonempty := by
  refine ⟨0, openBall_subset_interior d ?_⟩
  simp

theorem norm_le_l1 {d : ℕ} (x : Vec d) : ‖x‖ ≤ l1 x := by
  have hl1 : 0 ≤ l1 x := Finset.sum_nonneg (fun j _ => abs_nonneg (x.ofLp j))
  apply (sq_le_sq₀ (norm_nonneg x) hl1).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ j : Fin d, |x.ofLp j|^2 := by simp [sq_abs]
    _ ≤ ∑ j : Fin d, |x.ofLp j| * l1 x := by
      apply Finset.sum_le_sum
      intro j _
      rw [pow_two]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact Finset.single_le_sum (fun k _ => abs_nonneg (x.ofLp k)) (Finset.mem_univ j)
    _ = _ := by rw [← Finset.sum_mul, ← l1, pow_two]

theorem isClosed_body (d : ℕ) : IsClosed (body d) := by
  apply isClosed_le _ continuous_const
  unfold l1
  exact continuous_finsetSum _ (fun j _ => (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).abs)

theorem isCompact_body (d : ℕ) : IsCompact (body d) := by
  apply (isCompact_closedBall (0 : Vec d) (Real.sqrt (d : ℝ))).of_isClosed_subset
    (isClosed_body d)
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_l1 x).trans hx

#print axioms l1_le_norm
#print axioms isCompact_body
#print axioms closedBall_subset
#print axioms positive_axis_mem
#print axioms negative_axis_mem
#print axioms convex_body
#print axioms interior_nonempty

end P4CrosspolyBody
