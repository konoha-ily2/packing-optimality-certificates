-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Ap12Cap.D5

namespace PackLean.NS5L.Ap12Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 区切り 51 の検査（山 stk51 から歩いて全部受理、山が stk52）。 -/
theorem seg51_ok : segOkT cfg stk51 seg51 stk52 = true := by decide +kernel

end PackLean.NS5L.Ap12Cap
