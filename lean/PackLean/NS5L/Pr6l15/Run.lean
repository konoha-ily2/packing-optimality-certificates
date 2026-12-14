-- 自動で書き出したもの（pp/newsolids/ns5l/export_tree.py --seg）。手で直さない。
import PackLean.NS5L.Pr6l15.Seg0
import PackLean.NS5L.Pr6l15.Seg1
import PackLean.NS5L.Pr6l15.Seg2
import PackLean.NS5L.Pr6l15.Seg3
import PackLean.NS5L.Pr6l15.Seg4
import PackLean.NS5L.Pr6l15.Seg5
import PackLean.NS5L.Pr6l15.Seg6
import PackLean.NS5L.Pr6l15.Seg7
import PackLean.NS5L.Pr6l15.Seg8
import PackLean.NS5L.Pr6l15.Seg9
import PackLean.NS5L.Pr6l15.Seg10
import PackLean.NS5L.Pr6l15.Seg11
import PackLean.NS5L.Pr6l15.Seg12
import PackLean.NS5L.Pr6l15.Seg13
import PackLean.NS5L.Pr6l15.Seg14
import PackLean.NS5L.Pr6l15.Seg15
import PackLean.NS5L.Pr6l15.Seg16
import PackLean.NS5L.Pr6l15.Seg17
import PackLean.NS5L.Pr6l15.Seg18
import PackLean.NS5L.Pr6l15.Seg19
import PackLean.NS5L.Pr6l15.Seg20
import PackLean.NS5L.Pr6l15.Seg21

namespace PackLean.NS5L.Pr6l15
open PackLean.NS5L.Core

/-- 木の検査（全部受理、山が空）。区切り 22 本をつなぐ。 -/
theorem run_ok : runOk cfg toks = true := runOk_of_segOk (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append seg0_ok seg1_ok) seg2_ok) seg3_ok) seg4_ok) seg5_ok) seg6_ok) seg7_ok) seg8_ok) seg9_ok) seg10_ok) seg11_ok) seg12_ok) seg13_ok) seg14_ok) seg15_ok) seg16_ok) seg17_ok) seg18_ok) seg19_ok) seg20_ok) seg21_ok)

end PackLean.NS5L.Pr6l15
