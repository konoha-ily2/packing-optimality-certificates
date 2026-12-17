import p4_crosspoly_proper_rotations_1217_astra
import p4_quantitative_packing_1217_dot

namespace P4LowDimensions
open scoped InnerProductSpace BigOperators
open P4HadamardCore

def signs3 : SignRows 3 := ![![1,1,1],
  ![-1,1,-1],
  ![1,-1,-1],
  ![-1,-1,1]]
def signs7 : SignRows 7 := ![![1,1,1,1,1,1,1],
  ![-1,1,-1,1,-1,1,-1],
  ![1,-1,-1,1,1,-1,-1],
  ![-1,-1,1,1,-1,-1,1],
  ![1,1,1,-1,-1,-1,-1],
  ![-1,1,-1,-1,1,-1,1],
  ![1,-1,-1,-1,-1,1,1],
  ![-1,-1,1,-1,1,1,-1]]

theorem hadamard4 : ∃ M : Square 3, M.IsHadamard := by
  apply (exists_hadamard_iff_simplex_sign_rows 3).mpr
  exact ⟨signs3, by intro i j; fin_cases i <;> fin_cases j <;> decide, by unfold SimplexDots; decide⟩

theorem hadamard8 : ∃ M : Square 7, M.IsHadamard := by
  apply (exists_hadamard_iff_simplex_sign_rows 7).mpr
  exact ⟨signs7, by intro i j; fin_cases i <;> fin_cases j <;> decide, by unfold SimplexDots; decide⟩

theorem no_hadamard5 : ¬ ∃ M : Square 4, M.IsHadamard := by
  intro h
  obtain ⟨A,hA,hD⟩ := (exists_hadamard_iff_simplex_sign_rows 4).mp h
  have hh := simplex_sign_rows_four_dvd (d := 4) (by decide) hA hD
  exact (by decide : ¬ 4 ∣ (4 + 1 : ℕ)) hh

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Feasible (d : ℕ) (v : Fin (d+1) → Vec d) : Set ℝ :=
  {a | ∃ g : Fin (d+2) → Vec d ≃ᵃⁱ[ℝ] Vec d, P4QuantitativePacking.PackAt v a g}

theorem least_of_hadamard {d : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → Vec d)
    (hv : P4SimplexWalls.Gram d v) (hm : ∃ M : Square d, M.IsHadamard) :
    IsLeast (Feasible d v) (1+2/(d:ℝ)) := by
  constructor
  · obtain ⟨g,_,hf,hs⟩ :=
      (P4CrosspolyProper.simplex_crosspoly_proper_threshold_iff_hadamard hd v hv).mpr hm
    exact ⟨g,hf,hs⟩
  · rintro a ⟨g,hf,hs⟩
    exact (P4CriticalSigns.simplex_crosspoly_lower_and_critical_hadamard
      hd (by omega) v hv g hf hs).1

theorem five_octahedra (v : Fin 4 → Vec 3) (hv : P4SimplexWalls.Gram 3 v) :
    IsLeast (Feasible 3 v) (5/3) := by
  convert least_of_hadamard (by decide) v hv hadamard4 using 1; norm_num

theorem six_crosspolytopes_dim_four (v : Fin 5 → Vec 4) (hv : P4SimplexWalls.Gram 4 v) :
    3/2 + 1/512000 < sInf (Feasible 4 v) := by
  have h := P4QuantitativePacking.no_hadamard_gap_without_feasibility_premise
    (d := 4) (n := 6) (by decide) (by decide) v hv no_hadamard5
  norm_num at h ⊢
  exact h

theorem nine_crosspolytopes_dim_seven (v : Fin 8 → Vec 7) (hv : P4SimplexWalls.Gram 7 v) :
    IsLeast (Feasible 7 v) (9/7) := by
  convert least_of_hadamard (by decide) v hv hadamard8 using 1; norm_num

#print axioms P4LowDimensions.five_octahedra
#print axioms P4LowDimensions.six_crosspolytopes_dim_four
#print axioms P4LowDimensions.nine_crosspolytopes_dim_seven
end P4LowDimensions


