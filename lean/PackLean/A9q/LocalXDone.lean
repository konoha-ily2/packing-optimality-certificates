import PackLean.A9q.LocalXFinal
import PackLean.A9q.LocalXK.LocalA
import PackLean.A9q.LocalXK.LocalB

/-!
# A9q stage 4: **`HLocX`** (the local hypothesis of the far part of way X), proved

Design: `plan/A9q_dodintet_eq_design.md` §10.5.  Stage 5 puts `hlocX` into `A9q.EqOfCert.eq_of_local`.
-/

namespace PackLean.A9q.LocalXDone

theorem hlocX : PackLean.A9q.FarX.HLocX :=
  PackLean.A9q.LocalXFinal.hlocX_of_runs PackLean.A9q.LocalXK.localA_okM PackLean.A9q.LocalXK.localB_okM

end PackLean.A9q.LocalXDone
