import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 simplex flag cover in real barycentric coordinates

For a finite simplex coordinate vector with a specified maximal coordinate,
prove that its cell is precisely the convex hull of subset means indexed
by subsets containing that coordinate. The proof peels the smallest
positive coordinate off the positive support; the support strictly shrinks.
No assumptions about regularity, position, or dimension are needed.

From lean/: lake env lean -j1 ../plan/codex_batch/p4_simplex_flag_cover_1217_astra.lean
-/

open scoped BigOperators

namespace P4SimplexFlagCover

set_option autoImplicit false

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def subsetMean (s : Finset ι) : ι → ℝ :=
  fun j => if j ∈ s then 1 / (s.card : ℝ) else 0

def generators (i : ι) : Set (ι → ℝ) :=
  {x | ∃ s : Finset ι, i ∈ s ∧ x = subsetMean s}

def coordinateCell (i : ι) : Set (ι → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1 ∧ ∀ j, x j ≤ x i}

private def positiveSet (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun j => 0 < x j)

omit [DecidableEq ι] in
@[simp] private theorem mem_positiveSet (x : ι → ℝ) (j : ι) :
    j ∈ positiveSet x ↔ 0 < x j := by
  simp [positiveSet]

private theorem sum_indicator_const (s : Finset ι) (c : ℝ) :
    (∑ j, if j ∈ s then c else 0) = (s.card : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp [nsmul_eq_mul]

theorem subsetMean_mem_cell (s : Finset ι) {i : ι} (hi : i ∈ s) :
    subsetMean s ∈ coordinateCell i := by
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr ⟨i, hi⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold subsetMean
    split <;> positivity
  · change (∑ j, if j ∈ s then 1 / (s.card : ℝ) else 0) = 1
    rw [sum_indicator_const, mul_div_cancel₀ _ hcard]
  · intro j
    by_cases hj : j ∈ s
    · simp [subsetMean, hi, hj]
    · simp [subsetMean, hi, hj]

omit [DecidableEq ι] in
theorem convex_coordinateCell (i : ι) : Convex ℝ (coordinateCell i) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀, hxsum, hxmax⟩ := hx
  obtain ⟨hy₀, hysum, hymax⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · intro j
    change 0 ≤ a * x j + b * y j
    exact add_nonneg (mul_nonneg ha (hx₀ j)) (mul_nonneg hb (hy₀ j))
  · change (∑ j, (a * x j + b * y j)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hxsum, hysum]
    simpa only [mul_one] using hab
  · intro j
    change a * x j + b * y j ≤ a * x i + b * y i
    exact add_le_add (mul_le_mul_of_nonneg_left (hxmax j) ha)
      (mul_le_mul_of_nonneg_left (hymax j) hb)

/-- Remove the smallest positive level and use strong induction on the
number of positive coordinates. A zero residual is allowed. -/
theorem nonnegative_multiple_of_flag_hull (i : ι) (x : ι → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hxmax : ∀ j, x j ≤ x i) :
    ∃ y ∈ convexHull ℝ (generators i), x = (∑ j, x j) • y := by
  have main (n : ℕ) : ∀ z : ι → ℝ, (positiveSet z).card = n →
      (∀ j, 0 ≤ z j) → (∀ j, z j ≤ z i) →
      ∃ y ∈ convexHull ℝ (generators i), z = (∑ j, z j) • y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hn hz hzmax
      by_cases hnz : (positiveSet z).Nonempty
      · obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image (positiveSet z) z hnz
        let m : ℝ := z j
        have hm : 0 < m := (mem_positiveSet z j).1 hj
        have hzi : 0 < z i := hm.trans_le (hzmax j)
        have hi : i ∈ positiveSet z := (mem_positiveSet z i).2 hzi
        let a : ℝ := ((positiveSet z).card : ℝ) * m
        let r : ι → ℝ := fun k => z k - (if k ∈ positiveSet z then m else 0)
        have hr : ∀ k, 0 ≤ r k := by
          intro k
          by_cases hk : k ∈ positiveSet z
          · simpa only [r, hk, ite_true] using sub_nonneg.mpr (hjmin k hk)
          · simpa only [r, hk, ite_false, sub_zero] using hz k
        have hrmax : ∀ k, r k ≤ r i := by
          intro k
          by_cases hk : k ∈ positiveSet z
          · simpa only [r, hk, hi, ite_true] using sub_le_sub_right (hzmax k) m
          · have hkzero : z k = 0 := le_antisymm
              (le_of_not_gt (fun hpos => hk ((mem_positiveSet z k).2 hpos))) (hz k)
            simpa only [r, hk, ite_false, sub_zero, hkzero] using hr i
        have hsub : positiveSet r ⊆ positiveSet z := by
          intro k hk
          by_contra hab
          have hpos := (mem_positiveSet r k).1 hk
          exact hab ((mem_positiveSet z k).2
            (by simpa only [r, hab, ite_false, sub_zero] using hpos))
        have hjnot : j ∉ positiveSet r := by
          intro hjr
          have hp := (mem_positiveSet r j).1 hjr
          have hzero : r j = 0 := by simp only [r, hj, ite_true, m, sub_self]
          rw [hzero] at hp
          exact (lt_irrefl 0) hp
        have hlt : (positiveSet r).card < n := by
          rw [← hn]
          exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨j, hj, hjnot⟩)
        obtain ⟨y, hy, hy_eq⟩ := ih (positiveSet r).card hlt r rfl hr hrmax
        let M : ℝ := ∑ k, z k
        let R : ℝ := ∑ k, r k
        have hM : 0 < M := Finset.sum_pos' (fun k _ => hz k) ⟨i, Finset.mem_univ _, hzi⟩
        have hR : 0 ≤ R := Finset.sum_nonneg (fun k _ => hr k)
        have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hm.le
        have hcard : ((positiveSet z).card : ℝ) ≠ 0 := by
          exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hnz)
        have hR_eq : R = M - a := by
          change (∑ k, (z k - (if k ∈ positiveSet z then m else 0))) = M - a
          rw [Finset.sum_sub_distrib, sum_indicator_const]
        have hweights : a / M + R / M = 1 := by
          rw [← add_div, hR_eq]
          have hsum : a + (M - a) = M := by ring
          rw [hsum, div_self hM.ne']
        have hgen : subsetMean (positiveSet z) ∈ convexHull ℝ (generators i) :=
          subset_convexHull ℝ (generators i) ⟨positiveSet z, hi, rfl⟩
        refine ⟨(a / M) • subsetMean (positiveSet z) + (R / M) • y, ?_, ?_⟩
        · exact convex_convexHull ℝ (generators i) hgen hy
            (div_nonneg ha hM.le) (div_nonneg hR hM.le) hweights
        · change z = M • ((a / M) • subsetMean (positiveSet z) + (R / M) • y)
          simp only [smul_add, smul_smul, mul_div_cancel₀ _ hM.ne']
          change z = a • subsetMean (positiveSet z) + (∑ k, r k) • y
          rw [← hy_eq]
          funext k
          change z k = a * subsetMean (positiveSet z) k + r k
          by_cases hk : k ∈ positiveSet z
          · simp only [subsetMean, r, hk, ite_true, a]
            field_simp; ring
          · simp only [subsetMean, r, hk, ite_false, mul_zero, zero_add, sub_zero]
      · have hzero : z = 0 := by
          funext j
          exact le_antisymm
            (le_of_not_gt (fun hp => hnz ⟨j, (mem_positiveSet z j).2 hp⟩)) (hz j)
        refine ⟨subsetMean {i}, subset_convexHull ℝ (generators i) ⟨{i}, by simp, rfl⟩, ?_⟩
        simp [hzero]
  exact main (positiveSet x).card x rfl hx hxmax

/-- Equality of the coordinate cell and the hull of all subset means
whose subset contains the distinguished index. Ties are permitted. -/
theorem coordinateCell_eq_convexHull (i : ι) :
    coordinateCell i = convexHull ℝ (generators i) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨hx₀, hxsum, hxmax⟩ := hx
    obtain ⟨y, hy, hxy⟩ := nonnegative_multiple_of_flag_hull i x hx₀ hxmax
    rw [hxsum, one_smul] at hxy
    exact hxy.symm ▸ hy
  · apply convexHull_min _ (convex_coordinateCell i)
    rintro _ ⟨s, hi, rfl⟩
    exact subsetMean_mem_cell s hi


omit [DecidableEq ι] in
/-- Since a finite set of real coordinates has a maximum, the cells cover
the entire coordinate simplex. No uniqueness of the largest coordinate
is asserted on the boundaries. -/
theorem simplex_eq_iUnion_cells :
    {x : ι → ℝ | (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1} =
      ⋃ i, coordinateCell i := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx₀, hxsum⟩ := hx
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      change (∑ j ∈ (Finset.univ : Finset ι), x j) = 1 at hxsum
      rw [he, Finset.sum_empty] at hxsum
      exact zero_ne_one hxsum
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ x hne
    exact Set.mem_iUnion.mpr ⟨i, hx₀, hxsum, fun j => hmax j (Finset.mem_univ _)⟩
  · intro hx
    obtain ⟨i, hcell⟩ := Set.mem_iUnion.mp hx
    exact ⟨hcell.1, hcell.2.1⟩

section Image

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Turn barycentric coordinates into a point of the geometric simplex. -/
def barycentricMap (v : ι → E) : (ι → ℝ) →ₗ[ℝ] E where
  toFun x := ∑ j, x j • v j
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem barycentricMap_subsetMean (v : ι → E) (s : Finset ι) :
    barycentricMap v (subsetMean s) = (1 / (s.card : ℝ)) • ∑ j ∈ s, v j := by
  change (∑ j, (if j ∈ s then 1 / (s.card : ℝ) else 0) • v j) =
    (1 / (s.card : ℝ)) • ∑ j ∈ s, v j
  have h (j : ι) :
      ((if j ∈ s then 1 / (s.card : ℝ) else 0) • v j) =
        if j ∈ s then (1 / (s.card : ℝ)) • v j else 0 := by
    by_cases hj : j ∈ s <;> simp [hj]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.smul_sum]

/-- Geometric form: the image of the cell is the convex hull of barycentres
of all subsets of the vertex list containing the specified index. -/
theorem image_coordinateCell_eq_convexHull (v : ι → E) (i : ι) :
    barycentricMap v '' coordinateCell i =
      convexHull ℝ {p : E | ∃ s : Finset ι, i ∈ s ∧
        p = (1 / (s.card : ℝ)) • ∑ j ∈ s, v j} := by
  rw [coordinateCell_eq_convexHull, LinearMap.image_convexHull]
  congr 1
  ext p
  constructor
  · rintro ⟨x, ⟨s, hi, rfl⟩, rfl⟩
    exact ⟨s, hi, barycentricMap_subsetMean v s⟩
  · rintro ⟨s, hi, rfl⟩
    exact ⟨subsetMean s, ⟨s, hi, rfl⟩, barycentricMap_subsetMean v s⟩

end Image

end -- noncomputable section

end P4SimplexFlagCover

#print axioms P4SimplexFlagCover.subsetMean_mem_cell
#print axioms P4SimplexFlagCover.convex_coordinateCell
#print axioms P4SimplexFlagCover.nonnegative_multiple_of_flag_hull
#print axioms P4SimplexFlagCover.coordinateCell_eq_convexHull
#print axioms P4SimplexFlagCover.simplex_eq_iUnion_cells
#print axioms P4SimplexFlagCover.barycentricMap_subsetMean
#print axioms P4SimplexFlagCover.image_coordinateCell_eq_convexHull
