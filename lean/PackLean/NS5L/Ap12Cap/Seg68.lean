-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Ap12Cap.D6

namespace PackLean.NS5L.Ap12Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 68 の検査（山 stk68 から歩いて全部受理、山が stk69）。 -/
theorem seg68_ok : segOkT cfg stk68 seg68 stk69 = true := by decide +kernel

end PackLean.NS5L.Ap12Cap
