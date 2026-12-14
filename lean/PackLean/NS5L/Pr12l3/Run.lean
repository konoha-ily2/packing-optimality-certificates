-- 自動で書き出したもの（pp/newsolids/ns5l/export_tree.py --seg）。手で直さない。
import PackLean.NS5L.Pr12l3.Seg0
import PackLean.NS5L.Pr12l3.Seg1
import PackLean.NS5L.Pr12l3.Seg2
import PackLean.NS5L.Pr12l3.Seg3
import PackLean.NS5L.Pr12l3.Seg4

namespace PackLean.NS5L.Pr12l3
open PackLean.NS5L.Core

/-- 木の検査（全部受理、山が空）。区切り 5 本をつなぐ。 -/
theorem run_ok : runOk cfg toks = true := runOk_of_segOk (segOk_append (segOk_append (segOk_append (segOk_append seg0_ok seg1_ok) seg2_ok) seg3_ok) seg4_ok)

end PackLean.NS5L.Pr12l3
