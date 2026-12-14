-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Ap12Cap.D2

namespace PackLean.NS5L.Ap12Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 27 の検査（山 stk27 から歩いて全部受理、山が stk28）。 -/
theorem seg27_ok : segOkT cfg stk27 seg27 stk28 = true := by decide +kernel

end PackLean.NS5L.Ap12Cap
