-- 自動で書き出したもの（pp/newsolids/ns5l/export_tree.py --seg）。手で直さない。
import PackLean.NS5L.Ap5.Seg0
import PackLean.NS5L.Ap5.Seg1

namespace PackLean.NS5L.Ap5
open PackLean.NS5L.Core

/-- 木の検査（全部受理、山が空）。区切り 2 本をつなぐ。 -/
theorem run_ok : runOk cfg toks = true := runOk_of_segOk (segOk_append seg0_ok seg1_ok)

end PackLean.NS5L.Ap5
