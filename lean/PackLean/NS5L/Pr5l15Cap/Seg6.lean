-- 自動で書き出したもの（pp/newsolids/ns5l/export_tree.py --seg）。手で直さない。
import PackLean.NS5L.Pr5l15Cap.Data

namespace PackLean.NS5L.Pr5l15Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 6 の検査（山 stk6 から歩いて全部受理、山が stk7）。 -/
theorem seg6_ok : segOk cfg stk6 seg6 stk7 = true := by decide +kernel

end PackLean.NS5L.Pr5l15Cap
