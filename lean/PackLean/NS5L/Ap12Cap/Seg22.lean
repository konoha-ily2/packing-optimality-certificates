-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Ap12Cap.D2

namespace PackLean.NS5L.Ap12Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 22 の検査（山 stk22 から歩いて全部受理、山が stk23）。 -/
theorem seg22_ok : segOkT cfg stk22 seg22 stk23 = true := by decide +kernel

end PackLean.NS5L.Ap12Cap
