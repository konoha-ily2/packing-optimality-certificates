-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr3l3_global.py）。手で直さない。
import PackLean.NS5L.Pr6l2Side.D8

namespace PackLean.NS5L.Pr6l2Side
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 80 の検査（山 stk80 から歩いて全部受理、山が stk81）。 -/
theorem seg80_ok : segOkW cfg stk80 seg80 stk81 = true := by decide +kernel

end PackLean.NS5L.Pr6l2Side
