-- 自動で書き出したもの（pp/newsolids/ns5l/export_tree.py --seg）。手で直さない。
import PackLean.NS5L.Pr5l15Cap.Data

namespace PackLean.NS5L.Pr5l15Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 1 の検査（山 stk1 から歩いて全部受理、山が stk2）。 -/
theorem seg1_ok : segOk cfg stk1 seg1 stk2 = true := by decide +kernel

end PackLean.NS5L.Pr5l15Cap
