import p4_weak_separation_1217_astra

/-! Equality case for the inscribed-ball test: the unique possible directed
    unit separator of the surrounding bodies is the line of the ball centres. -/
namespace PackLean.P4

variable {E : Type*} [NormedAddCommGroup E]

private theorem interior_nonempty_of_unitBall {A : Set E} {a : E}
    (h : Metric.closedBall a 1 ⊆ A) : (interior A).Nonempty := by
  refine ⟨a, interior_maximal (Metric.ball_subset_closedBall.trans h)
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩

variable [InnerProductSpace ℝ E] [CompleteSpace E]

theorem critical_contact_support {A B : Set E} {v : E} (hv : ‖v‖ = 1)
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAb : Metric.closedBall 0 1 ⊆ A)
    (hBb : Metric.closedBall ((2 : ℝ) • v) 1 ⊆ B)
    (hd : Disjoint (interior A) (interior B)) :
    (∀ x ∈ A, inner ℝ v x ≤ 1) ∧ (∀ y ∈ B, 1 ≤ inner ℝ v y) := by
  obtain ⟨u, t, hu, hfa, hfb, _, _⟩ := weak_separator_unit_inner hA hB
    (interior_nonempty_of_unitBall hAb) (interior_nonempty_of_unitBall hBb) hd
  have huA : u ∈ A := hAb (by simp [Metric.mem_closedBall, dist_zero_right, hu])
  have hwB : (2 : ℝ) • v - u ∈ B := by
    apply hBb
    rw [Metric.mem_closedBall, dist_eq_norm,
      show (2 : ℝ) • v - u - (2 : ℝ) • v = -u by abel, norm_neg, hu]
  have h1 := hfa u huA
  rw [real_inner_self_eq_norm_sq, hu, one_pow] at h1
  have h2 := hfb ((2 : ℝ) • v - u) hwB
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow] at h2
  have huv : inner ℝ u v = 1 := by
    have h := real_inner_le_norm u v
    rw [hu, hv, one_mul] at h
    linarith
  have ht : t = 1 := by linarith
  have heq : u = v := by
    have hs := norm_sub_sq_real u v
    rw [hu, hv, huv] at hs
    have hs' : ‖u - v‖ ^ 2 = 0 := by linarith
    rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hs'
  simpa only [← heq, ← ht] using And.intro hfa hfb

/-- A point and its negative in the central piece give the absolute support test. -/
theorem critical_contact_abs_inner_le {A B : Set E} {v x : E} (hv : ‖v‖ = 1)
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAb : Metric.closedBall 0 1 ⊆ A)
    (hBb : Metric.closedBall ((2 : ℝ) • v) 1 ⊆ B)
    (hd : Disjoint (interior A) (interior B))
    (hx : x ∈ A) (hnx : -x ∈ A) : |inner ℝ v x| ≤ 1 := by
  have h := (critical_contact_support hv hA hB hAb hBb hd).1
  have hneg := h (-x) hnx
  rw [inner_neg_right] at hneg
  exact abs_le.mpr ⟨by linarith, h x hx⟩

#print axioms critical_contact_support
#print axioms critical_contact_abs_inner_le

end PackLean.P4
