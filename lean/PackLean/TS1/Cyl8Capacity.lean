import Mathlib

/-! The occupancy bound once the inward direction regions are disjoint. -/
namespace PackLean.TS1

open MeasureTheory Set
open scoped ENNReal BigOperators

theorem cyl8_measure_budget {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (Ω : Set α) (U : Fin n → Set α) (w : Fin n → ℝ≥0∞)
    (hm : ∀ i, MeasurableSet (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hsub : ∀ i, U i ⊆ Ω) (hw : ∀ i, w i ≤ μ (U i)) :
    ∑ i, w i ≤ μ Ω := by
  calc
    (∑ i, w i) ≤ ∑ i, μ (U i) := Finset.sum_le_sum (fun i _ => hw i)
    _ = μ (⋃ i, U i) := by rw [measure_iUnion hd hm,tsum_fintype]
    _ ≤ μ Ω := measure_mono (Set.iUnion_subset hsub)

/-- For a positive finite angular budget, a uniform reciprocal bound
on the capacity of each region bounds the number of regions. -/
theorem cyl8_measure_count {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n k : ℕ} (Ω : Set α) (U : Fin n → Set α)
    (hpos : 0 < μ Ω) (hfin : μ Ω ≠ ⊤)
    (hm : ∀ i, MeasurableSet (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hsub : ∀ i, U i ⊆ Ω) (hw : ∀ i, μ Ω ≤ (k : ℝ≥0∞) * μ (U i)) :
    n ≤ k := by
  have h : (n : ℝ≥0∞) * μ Ω ≤ (k : ℝ≥0∞) * μ Ω := calc
    _ = ∑ _ : Fin n, μ Ω := by simp
    _ ≤ ∑ i, (k : ℝ≥0∞) * μ (U i) := Finset.sum_le_sum (fun i _ => hw i)
    _ = (k : ℝ≥0∞) * ∑ i, μ (U i) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      gcongr
      exact cyl8_measure_budget μ Ω U _ hm hd hsub (fun _ => le_rfl)
  have h' := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).mp h
  exact_mod_cast h'

#print axioms cyl8_measure_count
#print axioms cyl8_measure_budget
end PackLean.TS1
