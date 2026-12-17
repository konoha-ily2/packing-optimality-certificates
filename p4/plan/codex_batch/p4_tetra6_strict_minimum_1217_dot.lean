import p4_tetra6_octa_strict_1217_astra
import p4_compact_witness_1217_dot
import p4_edge_units_1217_dot

namespace TetraSixStrict
open scoped InnerProductSpace

def FeasibleOcta (n : ℕ) (v : Fin 4 → E) : Set ℝ :=
  { a | ∃ g : Fin n → E ≃ᵃⁱ[ℝ] E, P4QuantitativePacking.PackAt v a g }

theorem minimum_strict {n : ℕ} (hn : 6 ≤ n)
    (v : Fin 4 → E) (hv : P4SimplexWalls.Gram 3 v) :
    ∃ a, IsLeast (FeasibleOcta n v) a ∧ 1 + 7 / Real.sqrt 78 < a := by
  obtain ⟨a,ha⟩ := P4CompactWitness.simplex_crosspoly_attains
    (d := 3) (n := n) (by decide) (by omega) v hv
  obtain ⟨g,hf,hs⟩ := ha.1
  exact ⟨a, ha, strictly_larger_at_every_placement hn v hv a g hf hs⟩

theorem strict_infimum {n : ℕ} (hn : 6 ≤ n)
    (v : Fin 4 → E) (hv : P4SimplexWalls.Gram 3 v) :
    1 + 7 / Real.sqrt 78 < sInf (FeasibleOcta n v) := by
  obtain ⟨a,ha,hstrict⟩ := minimum_strict hn v hv
  rwa [ha.csInf_eq]

/-- Edge-length ratio, so the piece edge is one in the reported units. -/
theorem strict_minimum_edge_ratio {n : ℕ} (hn : 6 ≤ n)
    (v : Fin 4 → E) (hv : P4SimplexWalls.Gram 3 v)
    {i j : Fin 4} (hij : i ≠ j) {k l : Fin 3} (hkl : k ≠ l) :
    ∃ a, IsLeast (FeasibleOcta n v) a ∧
      2 + 14 / Real.sqrt 78 <
        dist ((3*a) • v i) ((3*a) • v j) /
          dist (P4CrosspolyBody.axis k (Real.sqrt 3)) (P4CrosspolyBody.axis l (Real.sqrt 3)) := by
  obtain ⟨a,ha,hs⟩ := minimum_strict hn v hv
  have hpos : 0 ≤ a := le_trans (by positivity) hs.le
  refine ⟨a, ha, ?_⟩
  have h := P4EdgeUnits.edge_ratio (d := 3) (by decide) hv hij hkl hpos
    (show (0:ℝ) < 1 by norm_num)
  norm_num [one_smul] at h
  rw [h, show (14:ℝ) / Real.sqrt 78 = 2*(7/Real.sqrt 78) by ring]
  linarith

#print axioms TetraSixStrict.minimum_strict
#print axioms TetraSixStrict.strict_infimum
#print axioms TetraSixStrict.strict_minimum_edge_ratio
end TetraSixStrict

