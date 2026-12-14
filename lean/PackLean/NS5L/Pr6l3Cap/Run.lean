-- 自動で書き出したもの（pp/newsolids/ns5l/export_tree.py）。手で直さない。
import PackLean.NS5L.Pr6l3Cap.Data

namespace PackLean.NS5L.Pr6l3Cap
open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 木の検査（全部受理、山が空）。 -/
theorem run_ok : runOk cfg toks = true := by decide +kernel

end PackLean.NS5L.Pr6l3Cap
