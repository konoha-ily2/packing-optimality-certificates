import p4_critical_axis_tests_1217_dot
import p4_hadamard_core_1217_astra
import p4_hadamard_geometry_bridge_1217_astra

namespace P4CriticalSigns
open scoped BigOperators InnerProductSpace

theorem hadamard_of_critical_axis_tests {d : ℕ} (hd : 0 < d)
    (v : Fin (d+1) → Vec d) (hv : ∀ i, ‖v i‖ = 1)
    (hGram : ∀ i k, i ≠ k → ⟪v i, v k⟫_ℝ = -1/(d : ℝ))
    (hAxis : ∀ i j, |⟪v i, EuclideanSpace.single j (Real.sqrt (d : ℝ))⟫_ℝ| ≤ 1) :
    ∃ M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ, M.IsHadamard := by
  classical
  choose A hs hc using fun i => critical_axis_tests_force_sign hd (v i) (hv i) (hAxis i)
  have hvEq (i : Fin (d+1)) : P4HadamardGeometry.signed (A i) = v i := by
    ext j
    exact (hc i j).symm
  have hDots : P4HadamardCore.SimplexDots A := by
    intro i k hik
    have hu := P4HadamardGeometry.signed_inner hd (A i) (A k)
    rw [hvEq i, hvEq k, hGram i k hik] at hu
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    have hR : ((∑ j, A i j * A k j : ℤ) : ℝ) = -1 := by
      have hh := (div_left_inj' (ne_of_gt hdR)).mp hu.symm
      exact hh
    exact_mod_cast hR
  exact (P4HadamardCore.exists_hadamard_iff_simplex_sign_rows d).2 ⟨A, hs, hDots⟩

#print axioms hadamard_of_critical_axis_tests
end P4CriticalSigns
