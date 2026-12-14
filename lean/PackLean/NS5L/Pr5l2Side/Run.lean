-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr3l3_global.py）。手で直さない。
import PackLean.NS5L.Pr5l2Side.Seg0
import PackLean.NS5L.Pr5l2Side.Seg1
import PackLean.NS5L.Pr5l2Side.Seg2
import PackLean.NS5L.Pr5l2Side.Seg3
import PackLean.NS5L.Pr5l2Side.Seg4
import PackLean.NS5L.Pr5l2Side.Seg5
import PackLean.NS5L.Pr5l2Side.Seg6
import PackLean.NS5L.Pr5l2Side.Seg7

namespace PackLean.NS5L.Pr5l2Side
open PackLean.NS5L.Core

/-- 字句の並び（11431 個、区切り 8）。 -/
def toks : List TokW := seg0 ++ seg1 ++ seg2 ++ seg3 ++ seg4 ++ seg5 ++ seg6 ++ seg7

/-- 木の検査（全部受理、山が空）。区切り 8 本をつなぐ。 -/
theorem run_ok : runOkW cfg toks = true := runOkW_of_segOkW (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append seg0_ok seg1_ok) seg2_ok) seg3_ok) seg4_ok) seg5_ok) seg6_ok) seg7_ok)

end PackLean.NS5L.Pr5l2Side
