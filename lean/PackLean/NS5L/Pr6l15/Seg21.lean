-- 自動で書き出したもの（pp/newsolids/ns5l/export_tree.py --seg）。手で直さない。
import PackLean.NS5L.Pr6l15.Data

namespace PackLean.NS5L.Pr6l15
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 21 の検査（山 stk21 から歩いて全部受理、山が stk22）。 -/
theorem seg21_ok : segOk cfg stk21 seg21 stk22 = true := by decide +kernel

end PackLean.NS5L.Pr6l15
