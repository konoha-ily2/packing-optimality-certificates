-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr3l3_global.py）。手で直さない。
import PackLean.NS5L.Pr6l2Side.D3

namespace PackLean.NS5L.Pr6l2Side
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 36 の検査（山 stk36 から歩いて全部受理、山が stk37）。 -/
theorem seg36_ok : segOkW cfg stk36 seg36 stk37 = true := by decide +kernel

end PackLean.NS5L.Pr6l2Side
