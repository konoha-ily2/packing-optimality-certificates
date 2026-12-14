-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Ap12Cap.D5

namespace PackLean.NS5L.Ap12Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 58 の検査（山 stk58 から歩いて全部受理、山が stk59）。 -/
theorem seg58_ok : segOkT cfg stk58 seg58 stk59 = true := by decide +kernel

end PackLean.NS5L.Ap12Cap
