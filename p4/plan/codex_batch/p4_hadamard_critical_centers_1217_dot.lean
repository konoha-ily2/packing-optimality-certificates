import p4_hadamard_from_axis_1217_dot
import p4_crosspoly_body_1217_astra
import p4_critical_contact_support_1217_astra

namespace P4CriticalSigns
open scoped BigOperators InnerProductSpace

/-- Actual packing at the forced centres implies an integer Hadamard matrix.
Only the central piece needs its crosspolytope shape for this implication. -/
theorem hadamard_of_critical_centers {d : ℕ} (hd : 0 < d)
    (v : Fin (d+1) → Vec d) (hv : ∀ i, ‖v i‖ = 1)
    (hGram : ∀ i k, i ≠ k → ⟪v i, v k⟫_ℝ = -1/(d : ℝ))
    (O : Vec d ≃ₗᵢ[ℝ] Vec d) (B : Fin (d+1) → Set (Vec d))
    (hB : ∀ i, Convex ℝ (B i)) (hball : ∀ i, Metric.closedBall ((2 : ℝ) • v i) 1 ⊆ B i)
    (hdis : ∀ i, Disjoint (interior (O '' P4CrosspolyBody.body d)) (interior (B i))) :
    ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, M.IsHadamard := by
  let A := O '' P4CrosspolyBody.body d
  have hA : Convex ℝ A := (P4CrosspolyBody.convex_body d).linear_image O.toLinearEquiv.toLinearMap
  have hAb : Metric.closedBall (0 : Vec d) 1 ⊆ A := by
    intro x hx
    refine ⟨O.symm x, P4CrosspolyBody.closedBall_subset d ?_, O.apply_symm_apply x⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  apply hadamard_of_critical_axis_tests hd (fun i => O.symm (v i))
  · intro i
    simpa using hv i
  · intro i k hik
    rw [O.symm.inner_map_map]
    exact hGram i k hik
  · intro i j
    let x := EuclideanSpace.single j (Real.sqrt (d : ℝ))
    change |⟪O.symm (v i), x⟫_ℝ| ≤ 1
    have hx : O x ∈ A := ⟨x, P4CrosspolyBody.positive_axis_mem j, rfl⟩
    have hnx : -O x ∈ A := by
      rw [← map_neg]
      refine ⟨-x, ?_, rfl⟩
      change P4CrosspolyBody.l1 (-x) ≤ _
      simpa [P4CrosspolyBody.l1] using (show P4CrosspolyBody.l1 x ≤ _ from P4CrosspolyBody.positive_axis_mem j)
    have h := PackLean.P4.critical_contact_abs_inner_le (hv i) hA (hB i) hAb
      (hball i) (hdis i) hx hnx
    rw [← O.inner_map_map (O.symm (v i)) x, O.apply_symm_apply]
    exact h

#print axioms hadamard_of_critical_centers
end P4CriticalSigns
