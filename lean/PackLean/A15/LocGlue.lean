import PackLean.A15.LocHyp
import PackLean.A15.K.FarData

/-!
# A15 stage 3: glue for Main -- tools to build `LocDataX` from the bundling theorems

Design notes §18 (`plan/A15_design.md`, authors' working notes). The generated file `K/LocData.lean` (`export_k.py --only locdata`) proves, for each centre,
`RunsAt` (`surOk` per candidate, a tree per face), and `runs_of`, `ci_of` here turn these into the fields of `LocDataX`.

* `RunsAt P c side tube`: the content of `LocDataX.runs` (the items and face trees of centre c).
* `runs_of`: from `RunsAt` for each index of `P.cens` to the form of `runs`.
* `ci_of`: the `ci` field, from `CI = ciOf qd cenIv` (`CI_eq`) and the denominators dividing qd (uses `ConstsX.cen_mem`).
-/

namespace PackLean.A15

open PackLean.D40 (Prm Cen Poly LBox LTok rootBox faceList fullW decCand nth)
open PackLean.Formal.TetintLocalKD (LSeg)
open PackLean.A12 PackLean.A15.ConstsData

/-- Local-region data for centre c (on side `side`, tube flag `tube`) (the content of `LocDataX.runs`). -/
def RunsAt (P : Prm) (c side : ℕ) (tube : Bool) : Prop :=
  ∃ IT : List (Bool × Poly × Poly),
    (∀ it ∈ IT, ∃ code e ents, it = itemX P side tube code ents ∧ (decCand code).typ ≠ 2 ∧
      surOk tube e ents (locPXT side (mkTab side (centerMQX c)) (decCand code)) = true) ∧
    ∀ (fidx fi : ℕ) (fv : ℤ), (faceList tube)[fidx]? = some (fi, fv) → ∃ lo hi toks,
      rootBox P tube fi fv = some (lo, hi) ∧ LSeg P tube (fullW P tube) IT [⟨lo, hi⟩] toks []

/-- From `RunsAt` for each index to the form of `LocDataX.runs`. -/
theorem runs_of {P : Prm}
    (h : ∀ c < P.cens.length, RunsAt P c (P.cens.getD c ⟨[], 0, true⟩).side
      (P.cens.getD c ⟨[], 0, true⟩).tube) :
    ∀ (c : ℕ) (ce : Cen), P.cens[c]? = some ce → RunsAt P c ce.side ce.tube := by
  intro c ce hc
  have hlt : c < P.cens.length := (List.getElem?_eq_some_iff.1 hc).1
  have e : P.cens.getD c ⟨[], 0, true⟩ = ce := by
    rw [List.getD_eq_getElem?_getD, hc]; rfl
  rw [← e]; exact h c hlt

/-- Value of a numerator over a common denominator: if d divides qd then (a·(qd/d))/qd = a/d. -/
theorem ratEq {a d qd : ℤ} (hq : 0 < qd) (hd : qd % d = 0) :
    ((a * (qd / d) : ℤ) : ℝ) / qd = (a : ℝ) / d := by
  obtain ⟨m, hm⟩ : d ∣ qd := Int.dvd_of_emod_eq_zero hd
  have hd0 : d ≠ 0 := by rintro rfl; rw [hm] at hq; simp at hq
  have hm0 : m ≠ 0 := by rintro rfl; rw [hm] at hq; simp at hq
  subst hm
  rw [Int.mul_ediv_cancel_left m hd0]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  push_cast
  field_simp

/-- **The `LocDataX.ci` field**. -/
theorem ci_of {qd : ℤ} {CI : List (List ℤ × List ℤ)} (hq : 0 < qd) (hCI : CI = K.ciOf qd cenIv)
    (hdv : cenIv.all (fun cs => cs.all (fun c => qd % c.1.2 == 0 && qd % c.2.2 == 0)) = true)
    (hshape : (cenIv.length == 7 && cenIv.all (fun cs => cs.length == 4)) = true)
    (hnz : (CI.all fun iv => (List.range 4).any fun j =>
      decide (0 < nth iv.1 j 0) || decide (nth iv.2 j 0 < 0)) = true) :
    ∀ (c : ℕ) (iv : List ℤ × List ℤ), CI[c]? = some iv →
      (∀ j < 4, ((nth iv.1 j 0 : ℤ) : ℝ) / qd ≤ cenX c j ∧ cenX c j ≤ ((nth iv.2 j 0 : ℤ) : ℝ) / qd) ∧
      ∃ j < 4, 0 < nth iv.1 j 0 ∨ nth iv.2 j 0 < 0 := by
  intro c iv hc
  refine ⟨?_, ?_⟩
  · have hc' := hc
    rw [hCI, K.ciOf, List.getElem?_map] at hc'
    obtain ⟨cs, hcs, hiv⟩ := Option.map_eq_some_iff.1 hc'
    subst hiv
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hshape hdv
    have hcl : c < cenIv.length := (List.getElem?_eq_some_iff.1 hcs).1
    have hc7 : c < 7 := hshape.1 ▸ hcl
    have hcs_mem : cs ∈ cenIv := List.mem_of_getElem? hcs
    have h4 : cs.length = 4 := hshape.2 cs hcs_mem
    intro j hj
    have hjl : j < cs.length := by omega
    have hat : cenIvAt c j = cs[j] := by
      simp only [cenIvAt, List.getD_eq_getElem?_getD, hcs, Option.getD_some,
        List.getElem?_eq_getElem hjl]
    have hmem := cen_mem hc7 hj
    rw [hat] at hmem
    have hd := hdv cs hcs_mem cs[j] (List.getElem_mem hjl)
    simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjl,
      Option.map_some, Option.getD_some]
    rw [ratEq hq hd.1, ratEq hq hd.2]
    exact hmem
  · simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at hnz
    obtain ⟨j, hj, h⟩ := hnz iv (List.mem_of_getElem? hc)
    exact ⟨j, hj, h⟩

end PackLean.A15
