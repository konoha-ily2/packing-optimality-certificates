-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Pr5l3Cap.Seg0
import PackLean.NS5L.Pr5l3Cap.Seg1

namespace PackLean.NS5L.Pr5l3Cap
open PackLean.NS5L.Core

/-- 字句の並び（1851 個、区切り 2）。 -/
def toks : List TokT := seg0 ++ seg1

/-- 木の検査（全部受理、山が空）。区切り 2 本をつなぐ。 -/
theorem run_ok : runOkT cfg toks = true := runOkT_of_segOkT (segOkT_append seg0_ok seg1_ok)

end PackLean.NS5L.Pr5l3Cap
