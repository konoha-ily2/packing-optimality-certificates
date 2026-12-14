-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Ap12Cap.D7

namespace PackLean.NS5L.Ap12Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 71 の検査（山 stk71 から歩いて全部受理、山が stk72）。 -/
theorem seg71_ok : segOkT cfg stk71 seg71 stk72 = true := by decide +kernel

end PackLean.NS5L.Ap12Cap
