import PackLean.A9q.LocalXChk
import PackLean.A9q.LocalXData
import PackLean.A9q.ConstsX

/-!
# A9q stage 4: the small checks of the local lemma of way X on the data, in the kernel (no Mathlib)

Design: `plan/A9q_dodintet_eq_design.md` §10.5.  `tubeChkX` of the two wide K tubes and `bridgeOkX PL PX` (the
rational tubes of way Y inside the wide K tubes, the vertices of the two data agree).
-/

namespace PackLean.A9q.LocalX

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chkA : tubeChkX PL PL.tA = true := by decide +kernel
theorem chkB : tubeChkX PL PL.tB = true := by decide +kernel
theorem bridge_ok : bridgeOkX PL PackLean.A9q.PX = true := by decide +kernel

end PackLean.A9q.LocalX
