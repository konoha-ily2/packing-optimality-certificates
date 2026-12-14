-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr3l3_global.py）。手で直さない。
import PackLean.NS5L.Pr5l15Side.D1

namespace PackLean.NS5L.Pr5l15Side
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 13 の検査（山 stk13 から歩いて全部受理、山が stk14）。 -/
theorem seg13_ok : segOkW cfg stk13 seg13 stk14 = true := by decide +kernel

end PackLean.NS5L.Pr5l15Side
