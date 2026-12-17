import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# P4 LB1-5ab: fixed-orientation four-tetrahedron comparator

First working in exact simplex coordinates. A four-component displacement has
nonnegative barycentric entries summing to s-1. A strict common point is a
four-component point with sum s and every entry larger than both displacements.
-/

set_option autoImplicit false
open scoped BigOperators
namespace P4FixedTetra

abbrev Bary := Fin 4 → ℝ
abbrev Coord := Fin 3 → ℝ

def Mass (k : ℝ) (p : Bary) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = k

def StrictMeet (s : ℝ) (p q : Bary) : Prop :=
  ∃ x : Bary, (∑ i, x i = s) ∧ ∀ i, max (p i) (q i) < x i

def FixedFour (s : ℝ) (p : Fin 4 → Bary) : Prop :=
  (∀ i, Mass (s - 1) (p i)) ∧ ∀ i j, i ≠ j → ¬ StrictMeet s (p i) (p j)

def corner (j : Fin 4) : Bary := fun i => if i = j then 1 else 0

theorem strictMeet_iff (s : ℝ) (p q : Bary) :
    StrictMeet s p q ↔ (∑ i, max (p i) (q i)) < s := by
  classical
  constructor
  · rintro ⟨x, hx, hlt⟩
    rw [← hx]
    exact Finset.sum_lt_sum (fun i _ => (hlt i).le)
      ⟨(0 : Fin 4), Finset.mem_univ _, hlt 0⟩
  · intro hs
    let ε : ℝ := (s - ∑ i, max (p i) (q i)) / 4
    have hε : 0 < ε := div_pos (sub_pos.mpr hs) (by norm_num)
    refine ⟨fun i => max (p i) (q i) + ε, ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      dsimp [ε]
      ring
    · intro i
      linarith

/-- For s < 2 any two contained translates overlap in their relative interiors. -/
theorem two_meet_below_two (s : ℝ) (p q : Bary) (hs : s < 2)
    (hp : Mass (s - 1) p) (hq : Mass (s - 1) q) : StrictMeet s p q := by
  rw [strictMeet_iff]
  have H : (∑ i, max (p i) (q i)) ≤ ∑ i, (p i + q i) := by
    apply Finset.sum_le_sum
    intro i _
    exact max_le (le_add_of_nonneg_right (hq.1 i)) (le_add_of_nonneg_left (hp.1 i))
  rw [Finset.sum_add_distrib, hp.2, hq.2] at H
  linarith

/-- At s = 2 the supports of the displacement vectors characterize disjointness. -/
theorem meet_at_two_iff (p q : Bary) (hp : Mass 1 p) (hq : Mass 1 q) :
    StrictMeet 2 p q ↔ ∃ i, 0 < p i ∧ 0 < q i := by
  rw [strictMeet_iff]
  have H : (∑ i, max (p i) (q i)) + (∑ i, min (p i) (q i)) = 2 := by
    rw [← Finset.sum_add_distrib]
    trans ∑ i, (p i + q i)
    · exact Finset.sum_congr rfl (fun i _ => by
        rcases le_total (p i) (q i) with h | h
        · rw [max_eq_right h, min_eq_left h, add_comm]
        · rw [max_eq_left h, min_eq_right h])
    · rw [Finset.sum_add_distrib, hp.2, hq.2]
      norm_num
  have hpos : (0 < ∑ i, min (p i) (q i)) ↔ ∃ i, 0 < min (p i) (q i) := by
    simpa only [Finset.mem_univ, true_and] using
      (Finset.sum_pos_iff_of_nonneg (s := (Finset.univ : Finset (Fin 4)))
        (fun i _ => le_min (hp.1 i) (hq.1 i)))
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hpos.mp (by linarith)
    exact ⟨i, hi.trans_le (min_le_left _ _), hi.trans_le (min_le_right _ _)⟩
  · rintro ⟨i, hi, hj⟩
    have hpmin := hpos.mpr ⟨i, lt_min hi hj⟩
    linarith

theorem fixed_four_lower (s : ℝ) (p : Fin 4 → Bary) (h : FixedFour s p) : 2 ≤ s := by
  by_contra! hs
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  exact h.2 0 1 h01 (two_meet_below_two s (p 0) (p 1) hs (h.1 0) (h.1 1))

theorem four_at_two_corners (p : Fin 4 → Bary) (h : FixedFour 2 p) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, p i = corner (e i) := by
  classical
  have hm (i : Fin 4) : Mass 1 (p i) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using h.1 i
  have hn (i : Fin 4) : ∃ j, 0 < p i j := by
    by_contra! H
    have H0 (j : Fin 4) : p i j = 0 := le_antisymm (H j) ((hm i).1 j)
    have heq : (∑ j, p i j) = 0 := by simp [H0]
    linarith [(hm i).2]
  choose pick hpick using hn
  have hinj : Function.Injective pick := by
    intro i j hij
    by_contra hne
    exact h.2 i j hne ((meet_at_two_iff (p i) (p j) (hm i) (hm j)).mpr
      ⟨pick i, hpick i, by simpa only [hij] using hpick j⟩)
  have hsurj : Function.Surjective pick := Finite.surjective_of_injective hinj
  have hzero (i j : Fin 4) (hij : j ≠ pick i) : p i j = 0 := by
    obtain ⟨i', hi'⟩ := hsurj j
    have hneq : i ≠ i' := fun h₁ => hij (by simpa only [h₁] using hi'.symm)
    have hnpos : ¬ 0 < p i j := by
      intro hpos
      exact h.2 i i' hneq ((meet_at_two_iff (p i) (p i') (hm i) (hm i')).mpr
        ⟨j, hpos, by simpa only [hi'] using hpick i'⟩)
    exact le_antisymm (le_of_not_gt hnpos) ((hm i).1 j)
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective pick ⟨hinj, hsurj⟩
  refine ⟨e, fun i => ?_⟩
  change p i = corner (pick i)
  have hsum : ∑ j, p i j = p i (pick i) := by
    calc
      ∑ j, p i j = ∑ j, if j = pick i then p i (pick i) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases he : j = pick i
        · simp [he]
        · simp [he, hzero i j he]
      _ = p i (pick i) := by simp
  funext j
  by_cases he : j = pick i
  · simp only [corner, he]
    exact hsum.symm.trans (hm i).2
  · simp only [corner, ite_eq_right he, hzero i j he]

theorem corner_packing : FixedFour 2 corner := by
  classical
  constructor
  · intro i
    constructor
    · intro j
      by_cases h : j = i <;> simp [corner, h]
    · norm_num [corner]
  · intro i j hij
    have hi : Mass 1 (corner i) := ⟨fun k => by
      by_cases h : k = i <;> simp [corner, h], by simp [corner]⟩
    have hj : Mass 1 (corner j) := ⟨fun k => by
      by_cases h : k = j <;> simp [corner, h], by simp [corner]⟩
    intro H
    obtain ⟨k, hk, hk'⟩ := (meet_at_two_iff (corner i) (corner j) hi hj).mp H
    have hki : k = i := by
      by_contra hne
      simp [corner, hne] at hk
    have hkj : k = j := by
      by_contra hne
      simp [corner, hne] at hk'
    exact hij (hki.symm.trans hkj)


/-- The standard three-dimensional simplex with total budget s. -/
def simplex (s : ℝ) : Set Coord := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ s}

/-- Its strict inequalities (the ordinary interior when s>0). -/
def strictSimplex (s : ℝ) : Set Coord := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < s}

def tile (t : Coord) : Set Coord := {x | x - t ∈ simplex 1}
def strictTile (t : Coord) : Set Coord := {x | x - t ∈ strictSimplex 1}

def posPart (z : Coord) : Coord := fun i => max (z i) 0
def negPart (z : Coord) : Coord := fun i => max (-z i) 0

theorem posPart_sub_negPart (z : Coord) : posPart z - negPart z = z := by
  funext i
  by_cases h : 0 ≤ z i
  · simp [posPart, negPart, Pi.sub_apply, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · have h' : z i ≤ 0 := le_of_not_ge h
    simp [posPart, negPart, Pi.sub_apply, max_eq_right h', max_eq_left (neg_nonneg.mpr h')]

/-- Exact difference-body formula used in the text. -/
theorem simplex_difference_iff (z : Coord) :
    (∃ x ∈ simplex 1, ∃ y ∈ simplex 1, x - y = z) ↔
    (∑ i, posPart z i) ≤ 1 ∧ (∑ i, negPart z i) ≤ 1 := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    subst z
    constructor
    · apply le_trans ?_ hx.2
      apply Finset.sum_le_sum
      intro i _
      change max (x i - y i) 0 ≤ x i
      exact max_le (sub_le_self _ (hy.1 i)) (hx.1 i)
    · apply le_trans ?_ hy.2
      apply Finset.sum_le_sum
      intro i _
      change max (-(x i - y i)) 0 ≤ y i
      exact max_le (by linarith [hx.1 i]) (hy.1 i)
  · rintro ⟨hx, hy⟩
    exact ⟨posPart z, ⟨fun i => le_max_right _ _, hx⟩,
      negPart z, ⟨fun i => le_max_right _ _, hy⟩, posPart_sub_negPart z⟩

/-- Both strict inequalities give a decomposition into strict points. -/
theorem strict_simplex_difference_iff (z : Coord) :
    (∃ x ∈ strictSimplex 1, ∃ y ∈ strictSimplex 1, x - y = z) ↔
    (∑ i, posPart z i) < 1 ∧ (∑ i, negPart z i) < 1 := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    subst z
    constructor
    · apply lt_of_le_of_lt ?_ hx.2
      apply Finset.sum_le_sum
      intro i _
      change max (x i - y i) 0 ≤ x i
      exact max_le (sub_le_self _ (hy.1 i).le) (hx.1 i).le
    · apply lt_of_le_of_lt ?_ hy.2
      apply Finset.sum_le_sum
      intro i _
      change max (-(x i - y i)) 0 ≤ y i
      exact max_le (by linarith [hx.1 i]) (hy.1 i).le
  · rintro ⟨hx, hy⟩
    let ε : ℝ := min (1 - ∑ i, posPart z i) (1 - ∑ i, negPart z i) / 6
    have he : 0 < ε := div_pos (lt_min (sub_pos.mpr hx) (sub_pos.mpr hy)) (by norm_num)
    have he₁ : 6 * ε ≤ 1 - ∑ i, posPart z i := by
      have H := min_le_left (1 - ∑ i, posPart z i) (1 - ∑ i, negPart z i)
      dsimp [ε]
      linarith
    have he₂ : 6 * ε ≤ 1 - ∑ i, negPart z i := by
      have H := min_le_right (1 - ∑ i, posPart z i) (1 - ∑ i, negPart z i)
      dsimp [ε]
      linarith
    refine ⟨fun i => posPart z i + ε, ⟨fun i => ?_, ?_⟩,
      fun i => negPart z i + ε, ⟨fun i => ?_, ?_⟩, ?_⟩
    · change 0 < max (z i) 0 + ε
      linarith [le_max_right (z i) 0]
    · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    · change 0 < max (-z i) 0 + ε
      linarith [le_max_right (-z i) 0]
    · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    · funext i
      change (posPart z i + ε) - (negPart z i + ε) = z i
      have H := congrFun (posPart_sub_negPart z) i
      change posPart z i - negPart z i = z i at H
      linarith

/-- Add the slack coordinate to a point. The total is always s. -/
def addSlack (s : ℝ) (x : Coord) : Bary := Fin.cons (s - ∑ i, x i) x

@[simp] theorem addSlack_zero (s : ℝ) (x : Coord) :
    addSlack s x 0 = s - ∑ i, x i := by simp [addSlack]

@[simp] theorem addSlack_succ (s : ℝ) (x : Coord) (i : Fin 3) :
    addSlack s x i.succ = x i := by simp [addSlack]

theorem sum_addSlack (s : ℝ) (x : Coord) :
    ∑ i, addSlack s x i = s := by
  rw [Fin.sum_univ_succ]
  simp

theorem addSlack_tail (s : ℝ) (x : Bary) (hx : ∑ i, x i = s) :
    addSlack s (fun i => x i.succ) = x := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [addSlack_zero]
    rw [Fin.sum_univ_succ] at hx
    linarith
  · simp

theorem mass_addSlack (s : ℝ) (x : Coord) : Mass s (addSlack s x) ↔ x ∈ simplex s := by
  constructor
  · intro hx
    refine ⟨fun i => ?_, ?_⟩
    · simpa using hx.1 i.succ
    · have H := hx.1 0
      simp only [addSlack_zero] at H
      linarith
  · rintro ⟨hx, hsum⟩
    refine ⟨fun j => ?_, sum_addSlack s x⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [addSlack_zero] using sub_nonneg.mpr hsum
    · simpa only [addSlack_succ] using hx i

/-- Containment in the simplex is exactly feasibility of the displacement slack. -/
theorem tile_subset_iff (s : ℝ) (t : Coord) :
    tile t ⊆ simplex s ↔ t ∈ simplex (s - 1) := by
  constructor
  · intro H
    have ht0 : t ∈ tile t := by simp [tile, simplex]
    let e : Coord := fun i => if i = 0 then 1 else 0
    have he : e ∈ simplex 1 := by
      refine ⟨fun i => ?_, ?_⟩
      · by_cases h : i = 0 <;> simp [e, h]
      · simp [e]
    have ht1 : e + t ∈ tile t := by
      simpa [tile] using he
    have hsum := (H ht1).2
    change (∑ i, (e i + t i)) ≤ s at hsum
    rw [Finset.sum_add_distrib] at hsum
    have heq : ∑ i, e i = 1 := by simp [e]
    rw [heq] at hsum
    exact ⟨(H ht0).1, by linarith⟩
  · intro ⟨ht, hsum⟩ x hx
    refine ⟨fun i => ?_, ?_⟩
    · have hh := hx.1 i
      change 0 ≤ x i - t i at hh
      linarith [ht i]
    · have hh := hx.2
      change (∑ i, (x i - t i)) ≤ 1 at hh
      rw [Finset.sum_sub_distrib] at hh
      linarith

theorem strictTile_iff_coordinates (s : ℝ) (t x : Coord) :
    x ∈ strictTile t ↔ ∀ i, addSlack (s - 1) t i < addSlack s x i := by
  change ((∀ i, 0 < x i - t i) ∧ (∑ i, (x i - t i)) < 1) ↔ _
  rw [Finset.sum_sub_distrib]
  constructor
  · intro ⟨hpos,hsum⟩ j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [addSlack_zero]
      linarith
    · simp only [addSlack_succ]
      linarith [hpos i]
  · intro h
    constructor
    · intro i
      have hh := h i.succ
      simp only [addSlack_succ] at hh
      linarith
    · have hh := h 0
      simp only [addSlack_zero] at hh
      linarith

theorem strictMeet_addSlack_iff (s : ℝ) (p q : Coord) :
    StrictMeet s (addSlack (s - 1) p) (addSlack (s - 1) q) ↔
    ∃ x, x ∈ strictTile p ∧ x ∈ strictTile q := by
  constructor
  · rintro ⟨b,hb,hlt⟩
    let x : Coord := fun i => b i.succ
    have hbx : addSlack s x = b := addSlack_tail s b hb
    refine ⟨x, (strictTile_iff_coordinates s p x).mpr ?_,
      (strictTile_iff_coordinates s q x).mpr ?_⟩
    · intro i
      rw [hbx]
      exact (le_max_left _ _).trans_lt (hlt i)
    · intro i
      rw [hbx]
      exact (le_max_right _ _).trans_lt (hlt i)
  · rintro ⟨x,hp,hq⟩
    exact ⟨addSlack s x, sum_addSlack s x,
      fun i => max_lt ((strictTile_iff_coordinates s p x).mp hp i)
        ((strictTile_iff_coordinates s q x).mp hq i)⟩

def CoordinatePacking (s : ℝ) (p : Fin 4 → Coord) : Prop :=
  (∀ i, tile (p i) ⊆ simplex s) ∧
  ∀ i j, i ≠ j → ¬ ∃ x, x ∈ strictTile (p i) ∧ x ∈ strictTile (p j)

theorem coordinatePacking_iff (s : ℝ) (p : Fin 4 → Coord) :
    CoordinatePacking s p ↔ FixedFour s (fun i => addSlack (s - 1) (p i)) := by
  constructor
  · intro h
    exact ⟨fun i => (mass_addSlack (s - 1) (p i)).mpr ((tile_subset_iff s (p i)).mp (h.1 i)),
      fun i j hij hmeet => h.2 i j hij ((strictMeet_addSlack_iff s (p i) (p j)).mp hmeet)⟩
  · intro h
    exact ⟨fun i => (tile_subset_iff s (p i)).mpr ((mass_addSlack (s - 1) (p i)).mp (h.1 i)),
      fun i j hij hmeet => h.2 i j hij ((strictMeet_addSlack_iff s (p i) (p j)).mpr hmeet)⟩

def coordinateCorner (i : Fin 4) : Coord := fun j => corner i j.succ

/-- No fixed-orientation four-packing exists below container edge ratio two. -/
theorem coordinate_lower (s : ℝ) (p : Fin 4 → Coord) (h : CoordinatePacking s p) : 2 ≤ s :=
  fixed_four_lower s _ ((coordinatePacking_iff s p).mp h)

theorem coordinate_corner_packing : CoordinatePacking 2 coordinateCorner := by
  apply (coordinatePacking_iff 2 coordinateCorner).mpr
  have hh : (fun i => addSlack (2 - 1) (coordinateCorner i)) = corner := by
    funext i
    change addSlack (2 - 1) (fun j => corner i j.succ) = corner i
    exact addSlack_tail (2 - 1) _ (corner_packing.1 i).2
  rw [hh]
  exact corner_packing

theorem coordinate_at_two_corners (p : Fin 4 → Coord) (h : CoordinatePacking 2 p) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, p i = coordinateCorner (e i) := by
  obtain ⟨e,he⟩ := four_at_two_corners _ ((coordinatePacking_iff 2 p).mp h)
  refine ⟨e, fun i => ?_⟩
  funext j
  simpa only [coordinateCorner, addSlack_succ] using congrFun (he i) j.succ


private theorem interior_perturb
    {S : Set Coord} (x e : Coord) (hx : x ∈ interior S) :
    ∃ δ : ℝ, 0 < δ ∧ x + δ • e ∈ S := by
  let F : ℝ → Coord := fun t => x + t • e
  have hF : Continuous F := continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen (F ⁻¹' interior S) := isOpen_interior.preimage hF
  have hx0 : (0 : ℝ) ∈ F ⁻¹' interior S := by simpa [F] using hx
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp hopen 0 hx0
  have he : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    linarith
  exact ⟨ε / 2, by linarith, interior_subset (hB he)⟩

theorem interior_simplex (s : ℝ) : interior (simplex s) = strictSimplex s := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' := interior_subset hx
    change (∀ i, 0 < x i) ∧ ∑ i, x i < s
    constructor
    · intro i
      by_contra! hi
      have hxi : x i = 0 := le_antisymm hi (hx'.1 i)
      let e : Coord := fun j => if j = i then -1 else 0
      obtain ⟨δ,hδ,hδmem⟩ := interior_perturb x e hx
      have H := hδmem.1 i
      change 0 ≤ (x + δ • e) i at H
      simp [e, hxi, Pi.smul_apply, smul_eq_mul] at H
      linarith
    · by_contra! heq
      let e : Coord := fun i => if i = 0 then 1 else 0
      obtain ⟨δ,hδ,hδmem⟩ := interior_perturb x e hx
      have H := hδmem.2
      change (∑ i, (x i + δ * e i)) ≤ s at H
      have he : ∑ i, e i = 1 := by simp [e]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, he, mul_one] at H
      linarith
  · have hopen : IsOpen (strictSimplex s) := by
      have H : strictSimplex s =
          (⋂ i : Fin 3, {x : Coord | 0 < x i}) ∩ {x : Coord | ∑ i, x i < s} := by
        ext x
        simp [strictSimplex]
      rw [H]
      exact (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))).inter
        (isOpen_lt (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
    apply interior_maximal ?_ hopen
    rintro x ⟨hx,hs⟩
    exact ⟨fun i => (hx i).le, hs.le⟩

theorem interior_tile (t : Coord) : interior (tile t) = strictTile t := by
  let h : Coord ≃ₜ Coord := Homeomorph.subRight t
  change interior (h ⁻¹' simplex 1) = h ⁻¹' strictSimplex 1
  rw [← h.preimage_interior, interior_simplex]

/-- Coordinate packing uses the actual topological interiors. -/
theorem coordinatePacking_iff_interiors (s : ℝ) (p : Fin 4 → Coord) :
    CoordinatePacking s p ↔
      (∀ i, tile (p i) ⊆ simplex s) ∧
      ∀ i j, i ≠ j → Disjoint (interior (tile (p i))) (interior (tile (p j))) := by
  constructor
  · intro H
    exact ⟨H.1, fun i j hij => by
      rw [interior_tile, interior_tile, Set.disjoint_left]
      exact fun x hx hy => H.2 i j hij ⟨x,hx,hy⟩⟩
  · intro H
    exact ⟨H.1, fun i j hij ⟨x,hx,hy⟩ => by
      have hd := H.2 i j hij
      rw [interior_tile, interior_tile, Set.disjoint_left] at hd
      exact hd hx hy⟩


theorem convex_simplex (s : ℝ) : Convex ℝ (simplex s) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    change 0 ≤ a * x i + b * y i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change (∑ i, (a * x i + b * y i)) ≤ s
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      _ ≤ a * s + b * s :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = s := by rw [← add_mul, hab, one_mul]

theorem simplex_one_convexHull :
    simplex 1 = convexHull ℝ (Set.range coordinateCorner) := by
  have hcorner (i : Fin 4) : coordinateCorner i ∈ simplex 1 := by
    have H : Mass 1 (corner i) := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using corner_packing.1 i
    exact (mass_addSlack 1 (coordinateCorner i)).mp
      (by rw [show addSlack 1 (coordinateCorner i) = corner i from
        addSlack_tail 1 (corner i) H.2]; exact H)
  apply Set.Subset.antisymm
  · intro x hx
    let b := addSlack 1 x
    have hb : Mass 1 b := (mass_addSlack 1 x).mpr hx
    have H : (∑ i, b i • coordinateCorner i) ∈ convexHull ℝ (Set.range coordinateCorner) :=
      (convex_convexHull ℝ _).sum_mem (t := Finset.univ) (fun i _ => hb.1 i) hb.2
        (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    have hsum : (∑ i, b i • coordinateCorner i) = x := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        _ = ∑ i, if i = j.succ then b j.succ else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hij : i = j.succ
          · subst i
            simp [coordinateCorner, corner]
          · have hji : j.succ ≠ i := fun h => hij h.symm
            simp [coordinateCorner, corner, hij, hji]
        _ = x j := by simp [b]
    exact hsum ▸ H
  · exact convexHull_min (by rintro x ⟨i,rfl⟩; exact hcorner i) (convex_simplex 1)



/-- Below ratio two, the overlap already occurs for a pair in standard coordinates. -/
theorem coordinate_two_overlap_below_two (s : ℝ) (p q : Coord) (hs : s < 2)
    (hp : tile p ⊆ simplex s) (hq : tile q ⊆ simplex s) :
    ¬ Disjoint (interior (tile p)) (interior (tile q)) := by
  have hp' := (mass_addSlack (s - 1) p).mpr ((tile_subset_iff s p).mp hp)
  have hq' := (mass_addSlack (s - 1) q).mpr ((tile_subset_iff s q).mp hq)
  obtain ⟨x,hxp,hxq⟩ := (strictMeet_addSlack_iff s p q).mp
    (two_meet_below_two s _ _ hs hp' hq')
  rw [interior_tile, interior_tile, Set.disjoint_left]
  exact fun H => H hxp hxq

section AffineTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homothetic affine coordinates about the chosen corner a. -/
def physicalFrame (L : Coord ≃L[ℝ] E) (a : E) : Coord ≃ₜ E :=
  L.toHomeomorph.trans (Homeomorph.addRight a)

def physicalContainer (L : Coord ≃L[ℝ] E) (a : E) (s : ℝ) : Set E :=
  physicalFrame L a '' simplex s

/-- A translate of the fixed-orientation simplex in physical coordinates. -/
def physicalTile (L : Coord ≃L[ℝ] E) (t : E) : Set E :=
  {x | x - t ∈ L '' simplex 1}

theorem image_tile (L : Coord ≃L[ℝ] E) (a : E) (t : Coord) :
    physicalFrame L a '' tile t = physicalTile L (L t + a) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change L x + a - (L t + a) ∈ L '' simplex 1
    exact ⟨x - t, hx, by rw [map_sub, add_sub_add_right_eq_sub]⟩
  · rintro ⟨b,hb,hby⟩
    refine ⟨b + t, ?_, ?_⟩
    · simpa [tile] using hb
    · change L (b + t) + a = y
      rw [map_add, add_assoc]
      exact eq_sub_iff_add_eq.mp hby

def PhysicalPacking (L : Coord ≃L[ℝ] E) (a : E) (s : ℝ) (p : Fin 4 → E) : Prop :=
  (∀ i, physicalTile L (p i) ⊆ physicalContainer L a s) ∧
  ∀ i j, i ≠ j → Disjoint (interior (physicalTile L (p i))) (interior (physicalTile L (p j)))

theorem physicalPacking_iff (L : Coord ≃L[ℝ] E) (a : E) (s : ℝ) (p : Fin 4 → Coord) :
    PhysicalPacking L a s (fun i => L (p i) + a) ↔ CoordinatePacking s p := by
  rw [coordinatePacking_iff_interiors]
  simp only [PhysicalPacking, physicalContainer, ← image_tile L a,
    ← (physicalFrame L a).image_interior,
    Set.image_subset_image_iff (physicalFrame L a).injective,
    Set.disjoint_image_iff (physicalFrame L a).injective]

theorem physical_lower (L : Coord ≃L[ℝ] E) (a : E) (s : ℝ) (p : Fin 4 → E)
    (h : PhysicalPacking L a s p) : 2 ≤ s := by
  let q : Fin 4 → Coord := fun i => L.symm (p i - a)
  have he : (fun i => L (q i) + a) = p := by funext i; simp [q]
  rw [← he] at h
  exact coordinate_lower s q ((physicalPacking_iff L a s q).mp h)

theorem physical_corners_attain (L : Coord ≃L[ℝ] E) (a : E) :
    PhysicalPacking L a 2 (fun i => L (coordinateCorner i) + a) :=
  (physicalPacking_iff L a 2 coordinateCorner).mpr coordinate_corner_packing

theorem physical_at_two_corners (L : Coord ≃L[ℝ] E) (a : E) (p : Fin 4 → E)
    (h : PhysicalPacking L a 2 p) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, p i = L (coordinateCorner (e i)) + a := by
  let q : Fin 4 → Coord := fun i => L.symm (p i - a)
  have he : (fun i => L (q i) + a) = p := by funext i; simp [q]
  rw [← he] at h
  obtain ⟨e,hq⟩ := coordinate_at_two_corners q ((physicalPacking_iff L a 2 q).mp h)
  refine ⟨e, fun i => ?_⟩
  calc
    p i = L (q i) + a := (congrFun he i).symm
    _ = L (coordinateCorner (e i)) + a := by rw [hq i]


/-- The affine frame sends the standard simplex onto the convex hull of its
four physical corners. -/
theorem physical_unit_hull (L : Coord ≃L[ℝ] E) (a : E) :
    physicalContainer L a 1 =
      convexHull ℝ (Set.range (fun i => L (coordinateCorner i) + a)) := by
  let F : Coord →ᵃ[ℝ] E :=
    { toFun := fun x => L x + a
      linear := L.toContinuousLinearMap.toLinearMap
      map_vadd' := fun x y => by
        change L (y + x) + a = L y + (L x + a)
        rw [map_add, add_assoc] }
  rw [physicalContainer, simplex_one_convexHull]
  change F '' convexHull ℝ (Set.range coordinateCorner) = _
  rw [F.image_convexHull]
  apply congrArg (fun S : Set E => convexHull ℝ S)
  ext y
  constructor
  · rintro ⟨_, ⟨i,rfl⟩, rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨coordinateCorner i, ⟨i,rfl⟩, rfl⟩

/-- The parameter is genuinely a homothety ratio, not a coordinate convention. -/
theorem physical_homothetic (L : Coord ≃L[ℝ] E) (a : E) (s : ℝ) (hs : 0 < s) :
    physicalContainer L a s =
      (fun y : E => s • y + a) '' (L '' simplex 1) := by
  have hs' : s ≠ 0 := hs.ne'
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    let b : Coord := s⁻¹ • x
    have hb : b ∈ simplex 1 := by
      constructor
      · intro j
        change 0 ≤ s⁻¹ * x j
        exact mul_nonneg (inv_nonneg.mpr hs.le) (hx.1 j)
      · change (∑ j, s⁻¹ * x j) ≤ 1
        rw [← Finset.mul_sum]
        simpa [inv_mul_cancel₀ hs'] using mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hs.le)
    refine ⟨L b, ⟨b,hb,rfl⟩, ?_⟩
    change s • L b + a = L x + a
    simp [b, map_smul, smul_smul, mul_inv_cancel₀ hs']
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨s • x, ?_, ?_⟩
    · constructor
      · intro j
        change 0 ≤ s * x j
        exact mul_nonneg hs.le (hx.1 j)
      · change (∑ j, s * x j) ≤ s
        rw [← Finset.mul_sum]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hs.le
    · change L (s • x) + a = s • L x + a
      rw [map_smul]

/-- All nondegenerate tetrahedra in a three-dimensional normed real space
have the frame required above. Regularity is not needed. -/
theorem frame_from_vertices [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (v : Fin 4 → E) (hv : AffineIndependent ℝ v) :
    ∃ L : Coord ≃L[ℝ] E, ∀ i, L (coordinateCorner i) + v 0 = v i := by
  let f : Fin 3 → {i : Fin 4 // i ≠ 0} := fun i => ⟨i.succ,Fin.succ_ne_zero i⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.succ_inj.mp (congrArg Subtype.val h)
  have hlin : LinearIndependent ℝ (fun i : Fin 3 => v i.succ - v 0) :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv).comp f hf
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E := by simp [hdim]
  let b := basisOfLinearIndependentOfCardEqFinrank hlin hcard
  have hbi (i : Fin 3) : b i = v i.succ - v 0 := by simp [b]
  let L : Coord ≃L[ℝ] E := b.equivFunL.symm
  refine ⟨L, fun j => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) j
  · have h0 : coordinateCorner 0 = 0 := by
      funext i
      simp [coordinateCorner,corner]
    simp [h0]
  · have hL : L (coordinateCorner i.succ) = b i := by
      change b.equivFun.symm (coordinateCorner i.succ) = b i
      rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i]
      · simp [coordinateCorner,corner]
      · intro j _ hne
        simp [coordinateCorner,corner,hne]
      · simp
    rw [hL,hbi,sub_add_cancel]

theorem tetrahedron_has_frame [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (v : Fin 4 → E) (hv : AffineIndependent ℝ v) :
    ∃ L : Coord ≃L[ℝ] E,
      physicalContainer L (v 0) 1 = convexHull ℝ (Set.range v) ∧
      ∀ i, L (coordinateCorner i) + v 0 = v i := by
  obtain ⟨L,h⟩ := frame_from_vertices hdim v hv
  exact ⟨L, by simp only [physical_unit_hull, h], h⟩


/-- Reference tetrahedron recentered at the first listed vertex. -/
def referenceTetrahedron (v : Fin 4 → E) : Set E :=
  (fun x => x - v 0) '' convexHull ℝ (Set.range v)

def tetrahedronTranslate (v : Fin 4 → E) (t : E) : Set E :=
  {x | x - t ∈ referenceTetrahedron v}

def tetrahedronContainer (v : Fin 4 → E) (s : ℝ) : Set E :=
  (fun x : E => s • x + v 0) '' referenceTetrahedron v

def TetrahedronPacking (v : Fin 4 → E) (s : ℝ) (p : Fin 4 → E) : Prop :=
  (∀ i, tetrahedronTranslate v (p i) ⊆ tetrahedronContainer v s) ∧
  ∀ i j, i ≠ j → Disjoint (interior (tetrahedronTranslate v (p i)))
    (interior (tetrahedronTranslate v (p j)))

private theorem referenceTetrahedron_eq (v : Fin 4 → E) (L : Coord ≃L[ℝ] E)
    (hL : physicalContainer L (v 0) 1 = convexHull ℝ (Set.range v)) :
    referenceTetrahedron v = L '' simplex 1 := by
  rw [referenceTetrahedron, ← hL, physicalContainer, Set.image_image]
  congr 1
  funext x
  change L x + v 0 - v 0 = L x
  simp

theorem tetrahedronPacking_iff_frame (v : Fin 4 → E) (L : Coord ≃L[ℝ] E)
    (hL : physicalContainer L (v 0) 1 = convexHull ℝ (Set.range v))
    (s : ℝ) (hs : 0 < s) (p : Fin 4 → E) :
    TetrahedronPacking v s p ↔ PhysicalPacking L (v 0) s p := by
  simp only [TetrahedronPacking, tetrahedronTranslate, tetrahedronContainer,
    referenceTetrahedron_eq v L hL, ← physical_homothetic L (v 0) s hs,
    physicalTile, PhysicalPacking]

/-- Final comparison in physical coordinates: for any nondegenerate
tetrahedron, four fixed-orientation translates attain edge ratio two; no
positive smaller homothety admits them, and all optimal positions are the
corners up to permutation. In particular this applies to a regular tetrahedron. -/
theorem fixed_four_tetrahedron_comparator [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (v : Fin 4 → E) (hv : AffineIndependent ℝ v) :
    TetrahedronPacking v 2 v ∧
    (∀ (s : ℝ) (p : Fin 4 → E), 0 < s → TetrahedronPacking v s p → 2 ≤ s) ∧
    (∀ p : Fin 4 → E, TetrahedronPacking v 2 p →
      ∃ e : Fin 4 ≃ Fin 4, ∀ i, p i = v (e i)) := by
  obtain ⟨L,hL,hcorners⟩ := tetrahedron_has_frame hdim v hv
  refine ⟨?_, ?_, ?_⟩
  · apply (tetrahedronPacking_iff_frame v L hL 2 (by norm_num) v).mpr
    have H := physical_corners_attain L (v 0)
    simpa only [hcorners] using H
  · intro s p hs hp
    exact physical_lower L _ s p ((tetrahedronPacking_iff_frame v L hL s hs p).mp hp)
  · intro p hp
    obtain ⟨e,he⟩ := physical_at_two_corners L _ p
      ((tetrahedronPacking_iff_frame v L hL 2 (by norm_num) p).mp hp)
    exact ⟨e, fun i => (he i).trans (hcorners _)⟩

/-- The below-two pair obstruction transferred into physical coordinates. -/
theorem physical_two_overlap_below_two (L : Coord ≃L[ℝ] E) (a : E)
    (s : ℝ) (p q : E) (hs : s < 2)
    (hp : physicalTile L p ⊆ physicalContainer L a s)
    (hq : physicalTile L q ⊆ physicalContainer L a s) :
    ¬ Disjoint (interior (physicalTile L p)) (interior (physicalTile L q)) := by
  let p' := L.symm (p - a)
  let q' := L.symm (q - a)
  have he₁ : L p' + a = p := by simp [p']
  have he₂ : L q' + a = q := by simp [q']
  rw [← he₁, ← image_tile L a, physicalContainer,
    Set.image_subset_image_iff (physicalFrame L a).injective] at hp
  rw [← he₂, ← image_tile L a, physicalContainer,
    Set.image_subset_image_iff (physicalFrame L a).injective] at hq
  intro H
  apply coordinate_two_overlap_below_two s p' q' hs hp hq
  rw [← he₁, ← he₂] at H
  simpa only [← image_tile L a, ← (physicalFrame L a).image_interior,
    Set.disjoint_image_iff (physicalFrame L a).injective] using H

theorem tetrahedron_two_translates_overlap_below_two [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (v : Fin 4 → E) (hv : AffineIndependent ℝ v)
    (s : ℝ) (p q : E) (h₀ : 0 < s) (h₂ : s < 2)
    (hp : tetrahedronTranslate v p ⊆ tetrahedronContainer v s)
    (hq : tetrahedronTranslate v q ⊆ tetrahedronContainer v s) :
    ¬ Disjoint (interior (tetrahedronTranslate v p)) (interior (tetrahedronTranslate v q)) := by
  obtain ⟨L,hL,_⟩ := tetrahedron_has_frame hdim v hv
  simp only [tetrahedronTranslate, tetrahedronContainer, referenceTetrahedron_eq v L hL,
    ← physical_homothetic L (v 0) s h₀] at hp hq ⊢
  exact physical_two_overlap_below_two L _ s p q h₂ hp hq

end AffineTransfer

end P4FixedTetra

#print axioms P4FixedTetra.strictMeet_iff
#print axioms P4FixedTetra.two_meet_below_two
#print axioms P4FixedTetra.meet_at_two_iff
#print axioms P4FixedTetra.fixed_four_lower
#print axioms P4FixedTetra.four_at_two_corners
#print axioms P4FixedTetra.corner_packing
#print axioms P4FixedTetra.simplex_difference_iff
#print axioms P4FixedTetra.strict_simplex_difference_iff
#print axioms P4FixedTetra.coordinatePacking_iff
#print axioms P4FixedTetra.coordinate_lower
#print axioms P4FixedTetra.coordinate_corner_packing
#print axioms P4FixedTetra.coordinate_at_two_corners
#print axioms P4FixedTetra.interior_simplex
#print axioms P4FixedTetra.interior_tile
#print axioms P4FixedTetra.coordinatePacking_iff_interiors
#print axioms P4FixedTetra.simplex_one_convexHull
#print axioms P4FixedTetra.physicalPacking_iff
#print axioms P4FixedTetra.physical_lower
#print axioms P4FixedTetra.physical_corners_attain
#print axioms P4FixedTetra.physical_at_two_corners
#print axioms P4FixedTetra.physical_unit_hull
#print axioms P4FixedTetra.physical_homothetic
#print axioms P4FixedTetra.frame_from_vertices
#print axioms P4FixedTetra.tetrahedron_has_frame
#print axioms P4FixedTetra.tetrahedronPacking_iff_frame
#print axioms P4FixedTetra.fixed_four_tetrahedron_comparator

#print axioms P4FixedTetra.coordinate_two_overlap_below_two
#print axioms P4FixedTetra.physical_two_overlap_below_two
#print axioms P4FixedTetra.tetrahedron_two_translates_overlap_below_two
