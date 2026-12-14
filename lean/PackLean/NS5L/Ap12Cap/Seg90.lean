-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Ap12Cap.D9

namespace PackLean.NS5L.Ap12Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 90 の検査（山 stk90 から歩いて全部受理、山が stk91）。 -/
theorem seg90_ok : segOkT cfg stk90 seg90 stk91 = true := by decide +kernel

end PackLean.NS5L.Ap12Cap
