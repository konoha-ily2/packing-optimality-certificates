-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr3l3_global.py）。手で直さない。
import PackLean.NS5L.Pr5l15Side.Seg0
import PackLean.NS5L.Pr5l15Side.Seg1
import PackLean.NS5L.Pr5l15Side.Seg2
import PackLean.NS5L.Pr5l15Side.Seg3
import PackLean.NS5L.Pr5l15Side.Seg4
import PackLean.NS5L.Pr5l15Side.Seg5
import PackLean.NS5L.Pr5l15Side.Seg6
import PackLean.NS5L.Pr5l15Side.Seg7
import PackLean.NS5L.Pr5l15Side.Seg8
import PackLean.NS5L.Pr5l15Side.Seg9
import PackLean.NS5L.Pr5l15Side.Seg10
import PackLean.NS5L.Pr5l15Side.Seg11
import PackLean.NS5L.Pr5l15Side.Seg12
import PackLean.NS5L.Pr5l15Side.Seg13
import PackLean.NS5L.Pr5l15Side.Seg14
import PackLean.NS5L.Pr5l15Side.Seg15
import PackLean.NS5L.Pr5l15Side.Seg16
import PackLean.NS5L.Pr5l15Side.Seg17
import PackLean.NS5L.Pr5l15Side.Seg18
import PackLean.NS5L.Pr5l15Side.Seg19
import PackLean.NS5L.Pr5l15Side.Seg20
import PackLean.NS5L.Pr5l15Side.Seg21
import PackLean.NS5L.Pr5l15Side.Seg22
import PackLean.NS5L.Pr5l15Side.Seg23

namespace PackLean.NS5L.Pr5l15Side
open PackLean.NS5L.Core

/-- 字句の並び（36855 個、区切り 24）。 -/
def toks : List TokW := seg0 ++ seg1 ++ seg2 ++ seg3 ++ seg4 ++ seg5 ++ seg6 ++ seg7 ++ seg8 ++ seg9 ++ seg10 ++ seg11 ++ seg12 ++ seg13 ++ seg14 ++ seg15 ++ seg16 ++ seg17 ++ seg18 ++ seg19 ++ seg20 ++ seg21 ++ seg22 ++ seg23

/-- 木の検査（全部受理、山が空）。区切り 24 本をつなぐ。 -/
theorem run_ok : runOkW cfg toks = true := runOkW_of_segOkW (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append (segOkW_append seg0_ok seg1_ok) seg2_ok) seg3_ok) seg4_ok) seg5_ok) seg6_ok) seg7_ok) seg8_ok) seg9_ok) seg10_ok) seg11_ok) seg12_ok) seg13_ok) seg14_ok) seg15_ok) seg16_ok) seg17_ok) seg18_ok) seg19_ok) seg20_ok) seg21_ok) seg22_ok) seg23_ok)

end PackLean.NS5L.Pr5l15Side
