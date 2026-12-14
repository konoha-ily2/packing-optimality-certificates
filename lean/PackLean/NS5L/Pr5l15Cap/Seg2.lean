-- 自動で書き出したもの（pp/newsolids/ns5l/export_tree.py --seg）。手で直さない。
import PackLean.NS5L.Pr5l15Cap.Data

namespace PackLean.NS5L.Pr5l15Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 2 の検査（山 stk2 から歩いて全部受理、山が stk3）。 -/
theorem seg2_ok : segOk cfg stk2 seg2 stk3 = true := by decide +kernel

end PackLean.NS5L.Pr5l15Cap
