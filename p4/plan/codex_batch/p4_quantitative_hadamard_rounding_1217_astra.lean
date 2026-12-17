import p4_hadamard_core_1217_astra
import p4_hadamard_geometry_bridge_1217_astra
import p4_simplex_cell_1217_astra

/-! P4 LB1 quantitative Hadamard endpoint.
If integer sign rows, normalized as real vectors, approximate the regular
simplex Gram family with the prescribed norm error, then the integer dot
products are already exact. The geometric production of such rows is not
assumed or asserted here; it is a hypothesis of the bridge. -/

namespace P4QuantitativeHadamard

open scoped BigOperators InnerProductSpace

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem inner_error {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {x y a b : V} (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) :
    |⟪x, y⟫_ℝ - ⟪a, b⟫_ℝ| ≤ ‖x - a‖ + ‖y - b‖ := by
  have hid : ⟪x, y⟫_ℝ - ⟪a, b⟫_ℝ =
      ⟪x - a, y⟫_ℝ + ⟪a, y - b⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [hid]
  calc
    _ ≤ |⟪x - a, y⟫_ℝ| + |⟪a, y - b⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖x - a‖ + ‖y - b‖ := by
      simpa [hy, ha] using add_le_add (abs_real_inner_le_norm (x - a) y)
        (abs_real_inner_le_norm a (y - b))

/-- Exact dot-product recovery from an already-established norm bound.
The simplex directions can be in any common orientation. -/
theorem exact_integer_dots_of_approx_norm {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d + 1) → Vec d) (hv : ∀ i, ‖v i‖ = 1)
    (hGram : ∀ i k, i ≠ k → ⟪v i, v k⟫_ℝ = -1 / (d : ℝ))
    {A : P4HadamardCore.SignRows d} (hA : P4HadamardCore.AllSigns A)
    {E : ℝ} (hE : 0 ≤ E) (hsmall : E < 1 / (100 * (d : ℝ) ^ 2))
    (hclose : ∀ i, ‖P4HadamardGeometry.signed (A i) - v i‖ ≤ 3 * Real.sqrt E + 5 * E) :
    P4HadamardCore.SimplexDots A := by
  have hd' : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hmargin := P4SimplexCell.rounding_margin hdR hE hsmall
  have hunit (i) := P4HadamardGeometry.signed_unit hd' (hA i)
  intro i k hik
  have herror := inner_error (x := P4HadamardGeometry.signed (A i))
    (y := P4HadamardGeometry.signed (A k)) (a := v i) (b := v k) (hunit k) (hv i)
  rw [P4HadamardGeometry.signed_inner hd', hGram i k hik] at herror
  apply P4HadamardCore.strict_gap_recovers_dot hd'
  exact herror.trans_lt (by linarith [hclose i, hclose k])

theorem hadamard_of_approx_norm {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d + 1) → Vec d) (hv : ∀ i, ‖v i‖ = 1)
    (hGram : ∀ i k, i ≠ k → ⟪v i, v k⟫_ℝ = -1 / (d : ℝ))
    {A : P4HadamardCore.SignRows d} (hA : P4HadamardCore.AllSigns A)
    {E : ℝ} (hE : 0 ≤ E) (hsmall : E < 1 / (100 * (d : ℝ) ^ 2))
    (hclose : ∀ i, ‖P4HadamardGeometry.signed (A i) - v i‖ ≤ 3 * Real.sqrt E + 5 * E) :
    ∃ M : P4HadamardCore.Square d, M.IsHadamard :=
  (P4HadamardCore.exists_hadamard_iff_simplex_sign_rows d).mpr
    ⟨A, hA, exact_integer_dots_of_approx_norm hd v hv hGram hA hE hsmall hclose⟩

/-- Variant matching the coordinate form of the near-sign rounding lemma:
the normalized vector need not have been constructed with the same definition. -/
theorem hadamard_of_approx_coordinates {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d + 1) → Vec d) (hv : ∀ i, ‖v i‖ = 1)
    (hGram : ∀ i k, i ≠ k → ⟪v i, v k⟫_ℝ = -1 / (d : ℝ))
    {E : ℝ} (hE : 0 ≤ E) (hsmall : E < 1 / (100 * (d : ℝ) ^ 2))
    (hrows : ∀ i, ∃ (s : Fin d → ℤ) (f : Vec d),
      (∀ j, s j = 1 ∨ s j = -1) ∧
      (∀ j, f.ofLp j = (Real.sqrt (d : ℝ))⁻¹ * (s j : ℝ)) ∧
      ‖f - v i‖ ≤ 3 * Real.sqrt E + 5 * E) :
    ∃ M : P4HadamardCore.Square d, M.IsHadamard := by
  classical
  choose A f hs hcoord hclose using hrows
  apply hadamard_of_approx_norm hd v hv hGram (A := A) hs hE hsmall
  intro i
  have hf : P4HadamardGeometry.signed (A i) = f i := by
    ext j
    exact (hcoord i j).symm
  rw [hf]
  exact hclose i

#print axioms exact_integer_dots_of_approx_norm
#print axioms hadamard_of_approx_norm
#print axioms hadamard_of_approx_coordinates

end P4QuantitativeHadamard
