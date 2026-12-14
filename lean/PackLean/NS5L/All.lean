import PackLean.NS5L.Pr5Main
import PackLean.NS5L.Pr8l15Main
import PackLean.NS5L.Pr8l2Main
import PackLean.NS5L.Pr12l3Main
import PackLean.NS5L.Pr6l15Main
import PackLean.NS5L.Ap4Main
import PackLean.NS5L.Ap5Main
import PackLean.NS5L.AntiVert
import PackLean.NS5L.HullEq
import PackLean.NS5L.Pr3Loc
import PackLean.NS5L.Pr3Main
import PackLean.NS5L.Pr3Unique
import PackLean.NS5L.Pr3l1Main
import PackLean.NS5L.Pr8l3Main
import PackLean.NS5L.Pr6l3Main
import PackLean.NS5L.Ap12Main
import PackLean.NS5L.Ap6Main
import PackLean.NS5L.Ap8Main
import PackLean.NS5L.Pr6l2Main
import PackLean.NS5L.Pr5l2Main
import PackLean.NS5L.Pr5l15Main
import PackLean.NS5L.Pr5l3Main
import PackLean.NS5L.CentreN
import PackLean.NS5L.PlateauMain

/-!
# NS5L: the 21 cases in one file

The minimal edge of a cube that contains regular prisms or antiprisms: 21 cases (18 with 2 pieces, and 3 plateau cases with 3 or 4 pieces). This file imports the 21 main theorems together,
adds as corollaries the forms with reflections (`IsMinEdgeRefl`) and the closed forms of two antiprism values, and prints the axioms (`#print axioms`) at the end.
Importing everything in one file also shows that no two names clash.

## Where the claims and the main theorems are

| case | claim (`Prop`) | main theorem | with reflections |
|---|---|---|---|
| pr5incub_n02 | `Spec.lean`: `IsMinEdge (prism 5 1) cube 2 2` | `Pr5Main.lean`: `pr5incub_n02_holds` | `pr5incub_n02_refl` |
| pr8l15incub_n02 | `Spec.lean`: `IsMinEdge (prism 8 (3/2)) cube 2 3` | `Pr8l15Main.lean`: `pr8l15incub_n02_holds` | `pr8l15incub_n02_refl` |
| pr8l2incub_n02 | `Spec.lean`: `IsMinEdge (prism 8 2) cube 2 4` | `Pr8l2Main.lean`: `pr8l2incub_n02_holds` | `pr8l2incub_n02_refl` |
| pr12l3incub_n02 | `Spec.lean`: `IsMinEdge (prism 12 3) cube 2 6` | `Pr12l3Main.lean`: `pr12l3incub_n02_holds` | `pr12l3incub_n02_refl` |
| pr6l15incub_n02 | `Spec.lean`: `IsMinEdge (prism 6 (3/2)) cube 2 3` | `Pr6l15Main.lean`: `pr6l15incub_n02_holds` | `pr6l15incub_n02_refl` |
| ap4incub_n02 | `SpecAp.lean`: `IsMinEdge (antiprism 4) cube 2 (2 * antiH 4)` | `Ap4Main.lean`: `ap4incub_n02_holds` | `ap4incub_n02_refl` |
| ap5incub_n02 | `SpecAp.lean`: `IsMinEdge (antiprism 5) cube 2 (2 * antiH 5)` | `Ap5Main.lean`: `ap5incub_n02_holds` | `ap5incub_n02_refl` |
| pr3l3incub_n02 | `SpecPr3.lean`: `∃ s ∈ [2.67509, 2.67510], p3l3Poly s = 0 ∧ IsMinEdge (prism 3 3) cube 2 s` | `Pr3Main.lean`: `pr3l3incub_n02_holds` (upper bound: `Pr3Upper.lean`) | `pr3l3incub_n02_refl`; both with the same `s`: `pr3l3incub_n02_both` |
| pr3incub_n02 | `SpecS4.lean`: `IsMinEdge (prism 3 1) cube 2 (√6/2)` | `Pr3l1Main.lean`: `pr3incub_n02_holds` (upper bound: `Pr3l1Upper.lean`) | `pr3incub_n02_refl` (`Pr3l1Main.lean`) |
| pr8l3incub_n02 | `SpecS4.lean`: `IsMinEdge (prism 8 3) cube 2 ((4 + 3√2)/2)` | `Pr8l3Main.lean`: `pr8l3incub_n02_holds` (upper bound: `Pr8l3Upper.lean`) | `pr8l3incub_n02_refl` (`Pr8l3Main.lean`) |
| pr6l3incub_n02 | `SpecS4p6.lean`: `IsMinEdge (prism 6 3) cube 2 ((√2 + 2√6)/2)` | `Pr6l3Main.lean`: `pr6l3incub_n02_holds` (upper bound: `Pr6l3Upper.lean`) | `pr6l3incub_n02_refl` (`Pr6l3Main.lean`) |
| ap12incub_n02 | `SpecAp12.lean`: `IsMinEdge (antiprism 12) cube 2 (2 * circR 12 * cos (π / 24))` | `Ap12Main.lean`: `ap12incub_n02_holds` (lower bound: `Ap12Lower.lean`, upper bound: `Ap12PlateauUpper.lean`) | `ap12incub_n02_refl` |
| ap6incub_n02 | `SpecApW.lean`: `IsMinEdge (antiprism 6) cube 2 ((√2 + √6)/2)` | `Ap6Main.lean`: `ap6incub_n02_holds` (lower bound: the width lemma in `ApWidth.lean`) | `ap6incub_n02_refl` |
| ap8incub_n02 | `SpecApW.lean`: `IsMinEdge (antiprism 8) cube 2 (2 * circR 8 * cos (π / 16))` | `Ap8Main.lean`: `ap8incub_n02_holds` (lower bound: `Ap8Lower.lean`) | `ap8incub_n02_refl` |
| pr6l2incub_n02 | `Pr6l2Spec.lean`: `IsMinEdge (prism 6 2) cube 2 ((√2 + 2√6)/2)` | `Pr6l2Main.lean`: `pr6l2incub_n02_holds` (upper bound: `Pr6l2Upper.lean`) | `pr6l2incub_n02_refl` (`Pr6l2Main.lean`) |
| pr5l2incub_n02 | `Pr5l2Spec.lean`: `IsMinEdge (prism 5 2) cube 2 ((√(650 + 290√5) − 15 − 5√5)/4)` | `Pr5l2Main.lean`: `pr5l2incub_n02_holds` (upper bound: `Pr5l2Upper.lean`, bounds for the pentagon: `Pent5.lean`) | `pr5l2incub_n02_refl` (`Pr5l2Main.lean`) |
| pr5l15incub_n02 | `Pr5l15Spec.lean`: `IsMinEdge (prism 5 (3/2)) cube 2 ((√(650 + 290√5) − 15 − 5√5)/4)` | `Pr5l15Main.lean`: `pr5l15incub_n02_holds` (upper bound: `Pr5l15Upper.lean`, bounds for the pentagon: `Pent5.lean`) | `pr5l15incub_n02_refl` (`Pr5l15Main.lean`) |
| pr5l3incub_n02 | `SpecCd.lean`: `IsMinEdge (prism 5 3) cube 2 3` | `Pr5l3Main.lean`: `pr5l3incub_n02_holds` (lower bound: `Pr5l3Lower.lean`, upper bound: `Pr5l3PlateauUpper.lean` with two pieces) | `pr5l3incub_n02_refl` (`Pr5l3Main.lean`) |
| pr5l3incub_n03 | `SpecPlateau.lean`: `IsMinEdge (prism 5 3) cube 3 3` | `PlateauMain.lean`: `pr5l3incub_n03_holds` (lower bound: `pr5l3_centre` and `CentreN.lean`, upper bound: `pr5l3incub_n03_upper`) | `pr5l3incub_n03_refl` (`PlateauMain.lean`) |
| ap12incub_n03 | `SpecPlateau.lean`: `IsMinEdge (antiprism 12) cube 3 (2 * circR 12 * cos (π / 24))` | `PlateauMain.lean`: `ap12incub_n03_holds` (lower bound: `ap12_centre` and `CentreN.lean`, upper bound: `ap12incub_n03_upper`) | `ap12incub_n03_refl` (`PlateauMain.lean`) |
| ap12incub_n04 | `SpecPlateau.lean`: `IsMinEdge (antiprism 12) cube 4 (2 * circR 12 * cos (π / 24))` | `PlateauMain.lean`: `ap12incub_n04_holds` (upper bound: `ap12incub_n04_upper`) | `ap12incub_n04_refl` (`PlateauMain.lean`) |

Closed forms of the antiprism values: `2 * antiH 4 = 2 ^ (3/4)` (`ap4_value`), `2 * antiH 5 = √(2 + 2√5/5)` (`ap5_value`).
The claims in that form are `ap4incub_n02_closed` and `ap5incub_n02_closed` (with reflections `…_closed_refl`).

`IsMinEdge` allows rotations and translations only, `IsMinEdgeRefl` also reflections (defined in `Formal/Spec.lean`). Both are about
configurations with disjoint interiors (touching is allowed) and state only the value of the minimal edge, not the uniqueness of the configuration.

Vertices of the antiprisms: `AntiVert.lean` proves that the `2m` vertices lie in the piece (`apVert_mem`),
that the edges have length 1 (`apVert_dist_succ`, `apVert_dist_two`), and that the convex hull of the vertices lies in the piece (`convexHull_apVert_subset`, `convexHull_prismVert_subset`).
The converse (the piece lies in the convex hull of its vertices) and the equality are in `HullEq.lean` (for `3 ≤ m`): `prism_eq_convexHull`, `antiprism_eq_convexHull`.
It is imported here and its axioms are printed at the end.

## Status

`Spec.lean` and the other statement files only state claims (`Prop`).
The proofs are in the files of the table above.
All 21 cases are proved in Lean (main theorems in the `*Main.lean` of the table; axioms `propext`, `Classical.choice`, `Quot.sound` only).
pr6l15 is proved with the lemma `cap_face_hex` (`CapHex.lean`) in place of `cap_ineq`.

## A renamed lemma

`sqrt3_bounds` of `CapHex.lean` was renamed to `sqrt3_bounds_hex`, because it clashed with `sqrt3_bounds` of `Dodec.lean`
and `Pr12l3Main` and `Pr6l15Main` could not be imported together.
-/

namespace PackLean.NS5L

open Real PackLean.Formal

/-! ## Forms with reflections -/

/-- If the minimum with rotations only is `t`, and for `s < t` the pieces do not fit even with reflections, then the minimum with reflections is also `t`. -/
theorem isMinEdgeRefl_of {K : Set E3} {t : ℝ} (h : IsMinEdge K cube 2 t)
    (hl : ∀ {s : ℝ}, 0 ≤ s → s < t → ¬ FitsRefl K cube 2 s) : IsMinEdgeRefl K cube 2 t :=
  ⟨⟨h.1.1, h.1.2.fitsRefl⟩, fun _ hs => le_of_not_gt fun hlt => hl hs.1 hlt hs.2⟩

theorem pr5incub_n02_refl : IsMinEdgeRefl (prism 5 1) cube 2 2 :=
  isMinEdgeRefl_of pr5incub_n02_holds pr5_not_fitsRefl

theorem pr8l15incub_n02_refl : IsMinEdgeRefl (prism 8 (3 / 2)) cube 2 3 :=
  isMinEdgeRefl_of pr8l15incub_n02_holds pr8l15_not_fitsRefl

theorem pr8l2incub_n02_refl : IsMinEdgeRefl (prism 8 2) cube 2 4 :=
  isMinEdgeRefl_of pr8l2incub_n02_holds pr8l2_not_fitsRefl

theorem pr12l3incub_n02_refl : IsMinEdgeRefl (prism 12 3) cube 2 6 :=
  isMinEdgeRefl_of pr12l3incub_n02_holds pr12l3_not_fitsRefl

theorem pr6l15incub_n02_refl : IsMinEdgeRefl (prism 6 (3 / 2)) cube 2 3 :=
  isMinEdgeRefl_of pr6l15incub_n02_holds pr6l15_not_fitsRefl

theorem ap4incub_n02_refl : IsMinEdgeRefl (antiprism 4) cube 2 (2 * antiH 4) :=
  isMinEdgeRefl_of ap4incub_n02_holds ap4_not_fitsRefl

theorem ap5incub_n02_refl : IsMinEdgeRefl (antiprism 5) cube 2 (2 * antiH 5) :=
  isMinEdgeRefl_of ap5incub_n02_holds ap5_not_fitsRefl

theorem ap12incub_n02_refl : IsMinEdgeRefl (antiprism 12) cube 2 (2 * circR 12 * cos (π / 24)) :=
  isMinEdgeRefl_of ap12incub_n02_holds ap12_not_fitsRefl

theorem ap6incub_n02_refl : IsMinEdgeRefl (antiprism 6) cube 2 ((√2 + √6) / 2) :=
  isMinEdgeRefl_of ap6incub_n02_holds Ap6.ap6_not_fits

theorem ap8incub_n02_refl : IsMinEdgeRefl (antiprism 8) cube 2 (2 * circR 8 * cos (π / 16)) :=
  isMinEdgeRefl_of ap8incub_n02_holds ap8_not_fits

/-- pr3l3 with reflections (a root `s` in the same interval). -/
theorem pr3l3incub_n02_refl : ∃ s : ℝ, 267509 / 100000 ≤ s ∧ s ≤ 267510 / 100000 ∧ p3l3Poly s = 0 ∧
    IsMinEdgeRefl (prism 3 3) cube 2 s := by
  obtain ⟨z, hl, hu, hf, a, b, hp, -⟩ := Pr3Root.pr3_root
  exact ⟨_, a, b, hp, isMinEdgeRefl_of ⟨⟨by linarith, Pr3Upper.pr3l3_fits hl hu hf⟩,
    fun s hs => le_of_not_gt fun h => pr3l3_not_fits hl hu hf hs.1 h hs.2⟩
    (fun hs0 hlt => pr3l3_not_fitsRefl hl hu hf hs0 hlt)⟩

/-- pr3l3: the minimum with rotations only and the minimum with reflections are the same `s`, as one statement
(`pr3l3incub_n02_holds` and `pr3l3incub_n02_refl` have separate `∃ s`, so their types do not say that the root is the same). -/
theorem pr3l3incub_n02_both : ∃ s : ℝ, 267509 / 100000 ≤ s ∧ s ≤ 267510 / 100000 ∧ p3l3Poly s = 0 ∧
    IsMinEdge (prism 3 3) cube 2 s ∧ IsMinEdgeRefl (prism 3 3) cube 2 s := by
  obtain ⟨z, hl, hu, hf, a, b, hp, -⟩ := Pr3Root.pr3_root
  have h : IsMinEdge (prism 3 3) cube 2 _ := ⟨⟨by linarith, Pr3Upper.pr3l3_fits hl hu hf⟩,
    fun s hs => le_of_not_gt fun h => pr3l3_not_fits hl hu hf hs.1 h hs.2⟩
  exact ⟨_, a, b, hp, h, isMinEdgeRefl_of h (fun hs0 hlt => pr3l3_not_fitsRefl hl hu hf hs0 hlt)⟩

/-! ## Closed forms of the antiprism values -/

/-- `2·antiH 4 = 2^(3/4) ≈ 1.6817928`. -/
theorem ap4_value : 2 * antiH 4 = (2 : ℝ) ^ (3 / 4 : ℝ) := by
  have h0 : 0 ≤ 2 * antiH 4 := by linarith [antiH_pos (m := 4) (by norm_num)]
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  refine (pow_left_inj₀ h0 h1 (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have e : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = (3 : ℕ) := by norm_num
  rw [e, Real.rpow_natCast,
    show (2 * antiH 4) ^ 4 = 16 * (antiH 4 ^ 2) ^ 2 by ring, antiH4_sq, div_pow, sq2]
  norm_num

/-- `2·antiH 5 = √(2 + 2√5/5) ≈ 1.7013016`. -/
theorem ap5_value : 2 * antiH 5 = √(2 + 2 * √5 / 5) := by
  have h0 : 0 ≤ 2 * antiH 5 := by linarith [antiH_pos (m := 5) (by norm_num)]
  rw [← Real.sqrt_sq h0, mul_pow, antiH5_sq]
  congr 1
  ring

theorem ap4incub_n02_closed : IsMinEdge (antiprism 4) cube 2 ((2 : ℝ) ^ (3 / 4 : ℝ)) :=
  ap4_value ▸ ap4incub_n02_holds

theorem ap5incub_n02_closed : IsMinEdge (antiprism 5) cube 2 (√(2 + 2 * √5 / 5)) :=
  ap5_value ▸ ap5incub_n02_holds

theorem ap4incub_n02_closed_refl : IsMinEdgeRefl (antiprism 4) cube 2 ((2 : ℝ) ^ (3 / 4 : ℝ)) :=
  ap4_value ▸ ap4incub_n02_refl

theorem ap5incub_n02_closed_refl : IsMinEdgeRefl (antiprism 5) cube 2 (√(2 + 2 * √5 / 5)) :=
  ap5_value ▸ ap5incub_n02_refl

end PackLean.NS5L

/-! ## Axioms (all of them only `propext`, `Classical.choice`, `Quot.sound`) -/

#print axioms PackLean.NS5L.pr5incub_n02_holds
#print axioms PackLean.NS5L.pr8l15incub_n02_holds
#print axioms PackLean.NS5L.pr8l2incub_n02_holds
#print axioms PackLean.NS5L.pr12l3incub_n02_holds
#print axioms PackLean.NS5L.pr6l15incub_n02_holds
#print axioms PackLean.NS5L.ap4incub_n02_holds
#print axioms PackLean.NS5L.ap5incub_n02_holds
#print axioms PackLean.NS5L.pr3l3incub_n02_holds
#print axioms PackLean.NS5L.pr3incub_n02_holds
#print axioms PackLean.NS5L.pr8l3incub_n02_holds
#print axioms PackLean.NS5L.pr6l3incub_n02_holds
#print axioms PackLean.NS5L.ap12incub_n02_holds
#print axioms PackLean.NS5L.ap6incub_n02_holds
#print axioms PackLean.NS5L.ap8incub_n02_holds
#print axioms PackLean.NS5L.pr6l2incub_n02_holds
#print axioms PackLean.NS5L.pr5l2incub_n02_holds
#print axioms PackLean.NS5L.pr5l15incub_n02_holds
#print axioms PackLean.NS5L.pr5l3incub_n02_holds
#print axioms PackLean.NS5L.pr5l3incub_n03_holds
#print axioms PackLean.NS5L.ap12incub_n03_holds
#print axioms PackLean.NS5L.ap12incub_n04_holds
#print axioms PackLean.NS5L.pr5incub_n02_refl
#print axioms PackLean.NS5L.pr8l15incub_n02_refl
#print axioms PackLean.NS5L.pr8l2incub_n02_refl
#print axioms PackLean.NS5L.pr12l3incub_n02_refl
#print axioms PackLean.NS5L.pr6l15incub_n02_refl
#print axioms PackLean.NS5L.ap4incub_n02_refl
#print axioms PackLean.NS5L.ap5incub_n02_refl
#print axioms PackLean.NS5L.pr3l3incub_n02_refl
#print axioms PackLean.NS5L.pr3l3incub_n02_both
#print axioms PackLean.NS5L.pr3l3incub_n02_unique
#print axioms PackLean.NS5L.pr3incub_n02_refl
#print axioms PackLean.NS5L.pr8l3incub_n02_refl
#print axioms PackLean.NS5L.pr6l3incub_n02_refl
#print axioms PackLean.NS5L.ap12incub_n02_refl
#print axioms PackLean.NS5L.ap6incub_n02_refl
#print axioms PackLean.NS5L.ap8incub_n02_refl
#print axioms PackLean.NS5L.pr6l2incub_n02_refl
#print axioms PackLean.NS5L.pr5l2incub_n02_refl
#print axioms PackLean.NS5L.pr5l15incub_n02_refl
#print axioms PackLean.NS5L.pr5l3incub_n02_refl
#print axioms PackLean.NS5L.pr5l3incub_n03_refl
#print axioms PackLean.NS5L.ap12incub_n03_refl
#print axioms PackLean.NS5L.ap12incub_n04_refl
#print axioms PackLean.NS5L.ap4incub_n02_closed
#print axioms PackLean.NS5L.ap5incub_n02_closed
#print axioms PackLean.NS5L.ap4incub_n02_closed_refl
#print axioms PackLean.NS5L.ap5incub_n02_closed_refl
#print axioms PackLean.NS5L.apVert_mem
#print axioms PackLean.NS5L.apVert_dist_succ
#print axioms PackLean.NS5L.apVert_dist_two
#print axioms PackLean.NS5L.convexHull_apVert_subset
#print axioms PackLean.NS5L.convexHull_prismVert_subset
#print axioms PackLean.NS5L.prism_eq_convexHull
#print axioms PackLean.NS5L.antiprism_eq_convexHull
#print axioms PackLean.NS5L.root_mem
#print axioms PackLean.NS5L.not_fitsWith_of_centre
#print axioms PackLean.NS5L.not_fits_of_centre
#print axioms PackLean.NS5L.pr5l3incub_n03_upper
#print axioms PackLean.NS5L.ap12incub_n03_upper
#print axioms PackLean.NS5L.ap12incub_n04_upper
