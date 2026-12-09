import PackLean.A15.K.LocData
import PackLean.A15.K.Far

/-!
# A15 stage 3: bundled far- and local-region certificate `tet_cert : TetCert VD 4 (s0X / 2)`

Design notes §18 (`plan/A15_design.md`, authors' working notes). Passes to `far_certX` (`FarSound`) the bundled far-region trees (`K.Far`: `ntree_ok`, `far_hb`),
the local-region hypotheses (`K.LocData`: `hlocA`, `hlocB`) and the constants checks (`Pre`).
Given the upper-bound configuration (`UpperX`: `Fits tet tet 2 s0X`), `eq_of_cert` yields the two statements (`main_of_fits`).
-/

namespace PackLean.A15

open PackLean.Formal PackLean.Formal.TetintFar
open PackLean.Formal.TetReduction (TetCert)
open PackLean.A15.K (PA PB CI ntree_ok far_hb hlocA hlocB)

/-- **Far- and local-region certificate** (scale s0X/2; trees checked by the kernel only). -/
theorem tet_cert : TetCert VD 4 (s0X / 2) :=
  far_certX far_constsA far_constsB nd_eq hlocA hlocB (kapX_A far_constsA.kd kapA)
    (kapX_B far_constsB.kd kapB) ntree_ok far_hb

/-- Given the upper-bound configuration, the two statements of `SpecEqTet`. -/
theorem main_of_fits (hfit : Fits tet tet 2 s0X) :
    tetintet_n02_eq_root ∧ tetintet_n02_eq_unique :=
  eq_of_cert tet_cert hfit

end PackLean.A15
