-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr5l3.py）。手で直さない。
import PackLean.NS5L.Ap8G.Seg0
import PackLean.NS5L.Ap8G.Seg1
import PackLean.NS5L.Ap8G.Seg2
import PackLean.NS5L.Ap8G.Seg3
import PackLean.NS5L.Ap8G.Seg4
import PackLean.NS5L.Ap8G.Seg5
import PackLean.NS5L.Ap8G.Seg6
import PackLean.NS5L.Ap8G.Seg7
import PackLean.NS5L.Ap8G.Seg8
import PackLean.NS5L.Ap8G.Seg9
import PackLean.NS5L.Ap8G.Seg10
import PackLean.NS5L.Ap8G.Seg11
import PackLean.NS5L.Ap8G.Seg12
import PackLean.NS5L.Ap8G.Seg13
import PackLean.NS5L.Ap8G.Seg14
import PackLean.NS5L.Ap8G.Seg15
import PackLean.NS5L.Ap8G.Seg16
import PackLean.NS5L.Ap8G.Seg17
import PackLean.NS5L.Ap8G.Seg18
import PackLean.NS5L.Ap8G.Seg19
import PackLean.NS5L.Ap8G.Seg20
import PackLean.NS5L.Ap8G.Seg21
import PackLean.NS5L.Ap8G.Seg22
import PackLean.NS5L.Ap8G.Seg23
import PackLean.NS5L.Ap8G.Seg24
import PackLean.NS5L.Ap8G.Seg25
import PackLean.NS5L.Ap8G.Seg26
import PackLean.NS5L.Ap8G.Seg27
import PackLean.NS5L.Ap8G.Seg28
import PackLean.NS5L.Ap8G.Seg29
import PackLean.NS5L.Ap8G.Seg30
import PackLean.NS5L.Ap8G.Seg31
import PackLean.NS5L.Ap8G.Seg32
import PackLean.NS5L.Ap8G.Seg33
import PackLean.NS5L.Ap8G.Seg34
import PackLean.NS5L.Ap8G.Seg35
import PackLean.NS5L.Ap8G.Seg36
import PackLean.NS5L.Ap8G.Seg37
import PackLean.NS5L.Ap8G.Seg38
import PackLean.NS5L.Ap8G.Seg39
import PackLean.NS5L.Ap8G.Seg40
import PackLean.NS5L.Ap8G.Seg41
import PackLean.NS5L.Ap8G.Seg42
import PackLean.NS5L.Ap8G.Seg43
import PackLean.NS5L.Ap8G.Seg44
import PackLean.NS5L.Ap8G.Seg45
import PackLean.NS5L.Ap8G.Seg46
import PackLean.NS5L.Ap8G.Seg47
import PackLean.NS5L.Ap8G.Seg48
import PackLean.NS5L.Ap8G.Seg49

namespace PackLean.NS5L.Ap8G
open PackLean.NS5L.Core

/-- 字句の並び（78823 個、区切り 50）。 -/
def toks : List TokT := seg0 ++ seg1 ++ seg2 ++ seg3 ++ seg4 ++ seg5 ++ seg6 ++ seg7 ++ seg8 ++ seg9 ++ seg10 ++ seg11 ++ seg12 ++ seg13 ++ seg14 ++ seg15 ++ seg16 ++ seg17 ++ seg18 ++ seg19 ++ seg20 ++ seg21 ++ seg22 ++ seg23 ++ seg24 ++ seg25 ++ seg26 ++ seg27 ++ seg28 ++ seg29 ++ seg30 ++ seg31 ++ seg32 ++ seg33 ++ seg34 ++ seg35 ++ seg36 ++ seg37 ++ seg38 ++ seg39 ++ seg40 ++ seg41 ++ seg42 ++ seg43 ++ seg44 ++ seg45 ++ seg46 ++ seg47 ++ seg48 ++ seg49

/-- 木の検査（全部受理、山が空）。区切り 50 本をつなぐ。 -/
theorem run_ok : runOkT cfg toks = true := runOkT_of_segOkT (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append (segOkT_append seg0_ok seg1_ok) seg2_ok) seg3_ok) seg4_ok) seg5_ok) seg6_ok) seg7_ok) seg8_ok) seg9_ok) seg10_ok) seg11_ok) seg12_ok) seg13_ok) seg14_ok) seg15_ok) seg16_ok) seg17_ok) seg18_ok) seg19_ok) seg20_ok) seg21_ok) seg22_ok) seg23_ok) seg24_ok) seg25_ok) seg26_ok) seg27_ok) seg28_ok) seg29_ok) seg30_ok) seg31_ok) seg32_ok) seg33_ok) seg34_ok) seg35_ok) seg36_ok) seg37_ok) seg38_ok) seg39_ok) seg40_ok) seg41_ok) seg42_ok) seg43_ok) seg44_ok) seg45_ok) seg46_ok) seg47_ok) seg48_ok) seg49_ok)

end PackLean.NS5L.Ap8G
