-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr3l3_global.py）。手で直さない。
import PackLean.NS5L.Pr3l3Side.D4

namespace PackLean.NS5L.Pr3l3Side
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 48 の検査（山 stk48 から歩いて全部受理、山が stk49）。 -/
theorem seg48_ok : segOkW cfg stk48 seg48 stk49 = true := by decide +kernel

end PackLean.NS5L.Pr3l3Side
