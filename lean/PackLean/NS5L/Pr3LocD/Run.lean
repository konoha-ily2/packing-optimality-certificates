import PackLean.NS5L.Pr3LocD.Poly
import PackLean.NS5L.Pr3LocD.Cfg
import PackLean.NS5L.Pr3LocD.Toks

/-! 書き出し `pp/newsolids/ns5l/export_pr3l3_local.py`（2026-12-05 18:56）。手で直さない。 -/

/-! # pr3l3 の近傍：係数の区間と木の検査（`decide +kernel`） -/

namespace PackLean.NS5L.Pr3LocD

open PackLean.NS5L.Core

set_option maxHeartbeats 0 in
theorem relW0 : relOk B5 D5 CC true dW0 lW0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem relW1 : relOk B5 D5 CC true dW1 lW1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem relW2 : relOk B5 D5 CC true dW2 lW2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem relA0 : relOk B5 D5 CC false dA0 lA0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem relA1 : relOk B5 D5 CC false dA1 lA1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem relA2 : relOk B5 D5 CC false dA2 lA2 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem relG0 : relOk B5 D5 CC true dG0 lG0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem relG1 : relOk B5 D5 CC true dG1 lG1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem run : runOkL cfg roots toks = true := by decide +kernel

end PackLean.NS5L.Pr3LocD
