-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Pr5l3Side.Seg0
import PackLean.NS5L.Pr5l3Side.Seg1
import PackLean.NS5L.Pr5l3Side.Seg2
import PackLean.NS5L.Pr5l3Side.Seg3
import PackLean.NS5L.Pr5l3Side.Seg4
import PackLean.NS5L.Pr5l3Side.Seg5

namespace PackLean.NS5L.Pr5l3Side
open PackLean.NS5L.Core

/-- 字句の並び（8119 個、区切り 6）。 -/
def toks : List TokT := seg0 ++ seg1 ++ seg2 ++ seg3 ++ seg4 ++ seg5

/-- 木の検査（全部受理、山が空）。区切り 6 本をつなぐ。 -/
theorem run_ok : runOkT cfg toks = true := runOkT_of_segOkT (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append seg0_ok seg1_ok) seg2_ok) seg3_ok) seg4_ok) seg5_ok)

end PackLean.NS5L.Pr5l3Side
