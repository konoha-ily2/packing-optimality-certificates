import PackLean.A15.K.FarData
import PackLean.A15.FarSound

/-!
# A15 stage 3: cheap checks needed after bundling (review 1r, item I1)

Design notes §18 (`plan/A15_design.md`, authors' working notes); review `plan/A15_review.md`, item I1. The constants checks not contained in the bundling output (`K/`)
are run first in a single file that reads only `FarData` (`PA`, `PB`, `CI`). All by `decide +kernel`.

* `far_constsA`, `far_constsB`: `TetintCover.FarConsts` (including `rotIntOk` and `vmapT` of `rots`, and `r0hm`).
* `kapA`, `kapB`, `nd_eq`: the Bool side of `hkA`, `hkB`, `hnd` in `far_certX`.
* `pb_same`: `PB` agrees with `PA` except for `kap` and `kd` (`cens`, `den`, `r0`, `hmax`, passed to `hlocB_congr`).
* `pa_du`, `pa_qd`, `pa_r0`, `pa_hm`, `pa_r0le`, `pa_hmle`, `pa_hmD`, `pa_rD`, `pa_mus`, `pa_len`, `pa_sides`, `pa_cens`:
  the constant fields of `LocDataX` (`du`, `qd`, `r0`, `hmax`, `ratToD`, `mus`, and the sides and number of centres).
* `cen_shape`: shape of the centre interval table `cenIv` (7 × 4 components).
* `ci_nz`: each of the 7 centre intervals has a component whose interval does not contain 0 (centre ≠ 0 in `cube_pointX`).
* `rootBox` for the 53 faces and `typ ≠ 2` for the 114 candidates need the names of faces and candidates, so they are checked inside the generated file `K/LocData.lean`.
-/

namespace PackLean.A15

open PackLean.D40 (Prm Cen ratToD nth)
open PackLean.Formal.TetintCover (FarConsts)
open PackLean.A15.K (PA PB CI)
open PackLean.A15.ConstsData (cenIv)

set_option maxRecDepth 100000

theorem far_constsA : FarConsts PA where
  nd := by decide +kernel
  den := by decide +kernel
  sd := by decide +kernel
  kd := by decide +kernel
  msign := by decide +kernel
  mus := by decide +kernel
  hm := by decide +kernel
  r0 := by decide +kernel
  r0hm := by decide +kernel
  rots := by decide +kernel

theorem far_constsB : FarConsts PB where
  nd := by decide +kernel
  den := by decide +kernel
  sd := by decide +kernel
  kd := by decide +kernel
  msign := by decide +kernel
  mus := by decide +kernel
  hm := by decide +kernel
  r0 := by decide +kernel
  r0hm := by decide +kernel
  rots := by decide +kernel

theorem kapA : kapOkA PA = true := by decide +kernel
theorem kapB : kapOkB PB = true := by decide +kernel
theorem nd_eq : PB.nd = PA.nd := by decide +kernel

theorem pb_same : PB.cens = PA.cens ∧ PB.den = PA.den ∧ PB.r0 = PA.r0 ∧ PB.hmax = PA.hmax ∧
    PB.qd = PA.qd := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Constant fields of `LocDataX PA CI` -/

theorem pa_du : 0 < PA.du := by decide +kernel
theorem pa_qd : 0 < PA.qd := by decide +kernel
theorem pa_r0 : 0 < PA.r0.2 := by decide +kernel
theorem pa_hm : 0 < PA.hmax.2 := by decide +kernel
theorem pa_r0le : PA.r0.1 ≤ PA.r0.2 := by decide +kernel
theorem pa_hmle : PA.hmax.1 ≤ PA.hmax.2 := by decide +kernel
theorem pa_hmD : ∃ v, ratToD PA.du PA.hmax = some v := ⟨1536, by decide +kernel⟩
theorem pa_rD : ∃ v, ratToD PA.du PA.r0 = some v := ⟨128, by decide +kernel⟩
theorem pa_mus : ∀ m ∈ PA.mus, 0 < m := by decide +kernel
theorem pa_len : PA.cens.length = 7 := by decide +kernel

theorem pa_sides : PA.cens.all (fun ce => ce.side == 0 || ce.side == 1) = true := by decide +kernel

theorem pa_cens : ∀ (c : ℕ) (ce : Cen), PA.cens[c]? = some ce → c < 7 ∧ (ce.side = 0 ∨ ce.side = 1) := by
  intro c ce h
  have hc := (List.getElem?_eq_some_iff.1 h).1
  have hs := pa_sides
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  exact ⟨pa_len ▸ hc, hs ce (List.mem_of_getElem? h)⟩

/-- Shape of the centre intervals (7 × 4 components). -/
theorem cen_shape : (cenIv.length == 7 && cenIv.all (fun cs => cs.length == 4)) = true := by
  decide +kernel

/-- Each centre interval has a component whose interval does not contain 0. -/
theorem ci_nz : (CI.all fun iv => (List.range 4).any fun j =>
    decide (0 < nth iv.1 j 0) || decide (nth iv.2 j 0 < 0)) = true := by decide +kernel

end PackLean.A15
