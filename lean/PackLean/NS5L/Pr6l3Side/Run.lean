-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr3l3_global.py）。手で直さない。
import PackLean.NS5L.Pr6l3Side.Seg0
import PackLean.NS5L.Pr6l3Side.Seg1
import PackLean.NS5L.Pr6l3Side.Seg2
import PackLean.NS5L.Pr6l3Side.Seg3
import PackLean.NS5L.Pr6l3Side.Seg4
import PackLean.NS5L.Pr6l3Side.Seg5
import PackLean.NS5L.Pr6l3Side.Seg6
import PackLean.NS5L.Pr6l3Side.Seg7
import PackLean.NS5L.Pr6l3Side.Seg8
import PackLean.NS5L.Pr6l3Side.Seg9
import PackLean.NS5L.Pr6l3Side.Seg10
import PackLean.NS5L.Pr6l3Side.Seg11
import PackLean.NS5L.Pr6l3Side.Seg12
import PackLean.NS5L.Pr6l3Side.Seg13
import PackLean.NS5L.Pr6l3Side.Seg14
import PackLean.NS5L.Pr6l3Side.Seg15
import PackLean.NS5L.Pr6l3Side.Seg16
import PackLean.NS5L.Pr6l3Side.Seg17
import PackLean.NS5L.Pr6l3Side.Seg18

namespace PackLean.NS5L.Pr6l3Side
open PackLean.NS5L.Core

/-- 字句の並び（30207 個、区切り 19）。 -/
def toks : List TokW := seg0 ++ seg1 ++ seg2 ++ seg3 ++ seg4 ++ seg5 ++ seg6 ++ seg7 ++ seg8 ++ seg9 ++ seg10 ++ seg11 ++ seg12 ++ seg13 ++ seg14 ++ seg15 ++ seg16 ++ seg17 ++ seg18

/-- 木の検査（全部受理、山が空）。区切り 19 本をつなぐ。 -/
theorem run_ok : runOkW cfg toks = true := runOkW_of_segOkW (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append seg0_ok seg1_ok) seg2_ok) seg3_ok) seg4_ok) seg5_ok) seg6_ok) seg7_ok) seg8_ok) seg9_ok) seg10_ok) seg11_ok) seg12_ok) seg13_ok) seg14_ok) seg15_ok) seg16_ok) seg17_ok) seg18_ok)

end PackLean.NS5L.Pr6l3Side
