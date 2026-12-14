-- 自動で書き出したもの（pp/newsolids/ns5l/export_tree.py --seg）。手で直さない。
import PackLean.NS5L.Pr5l15Cap.Seg0
import PackLean.NS5L.Pr5l15Cap.Seg1
import PackLean.NS5L.Pr5l15Cap.Seg2
import PackLean.NS5L.Pr5l15Cap.Seg3
import PackLean.NS5L.Pr5l15Cap.Seg4
import PackLean.NS5L.Pr5l15Cap.Seg5
import PackLean.NS5L.Pr5l15Cap.Seg6

namespace PackLean.NS5L.Pr5l15Cap
open PackLean.NS5L.Core

/-- 木の検査（全部受理、山が空）。区切り 7 本をつなぐ。 -/
theorem run_ok : runOk cfg toks = true := runOk_of_segOk (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append (segOk_append seg0_ok seg1_ok) seg2_ok) seg3_ok) seg4_ok) seg5_ok) seg6_ok)

end PackLean.NS5L.Pr5l15Cap
