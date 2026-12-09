-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f01 of the far segments 01 (v1.0.0 KR/Far01.lean), from the parts KR/Far01_q*.lean.
import PackLean.D44.Octinoct.KR.Far01_q0
import PackLean.D44.Octinoct.KR.Far01_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 1162 から歩 2075 まで（区間 30 本をつないだもの）。 -/
theorem f01 : (toks.drop 1162).foldl (wstepR P sbR) s_1162 = (toks.drop 2075).foldl (wstepR P sbR) s_2075 :=
  (segR (by decide) r_1162_1191).trans <| (segR (by decide) r_1191_1230).trans <| (segR (by decide) r_1230_1259).trans <| (segR (by decide) r_1259_1288).trans <| (segR (by decide) r_1288_1319).trans <| (segR (by decide) r_1319_1349).trans <| (segR (by decide) r_1349_1381).trans <| (segR (by decide) r_1381_1406).trans <| (segR (by decide) r_1406_1439).trans <| (segR (by decide) r_1439_1466).trans <| (segR (by decide) r_1466_1500).trans <| (segR (by decide) r_1500_1534).trans <| (segR (by decide) r_1534_1564).trans <| (segR (by decide) r_1564_1595).trans <| (segR (by decide) r_1595_1624).trans <| (segR (by decide) r_1624_1656).trans <| (segR (by decide) r_1656_1686).trans <| (segR (by decide) r_1686_1716).trans <| (segR (by decide) r_1716_1745).trans <| (segR (by decide) r_1745_1776).trans <| (segR (by decide) r_1776_1806).trans <| (segR (by decide) r_1806_1833).trans <| (segR (by decide) r_1833_1867).trans <| (segR (by decide) r_1867_1895).trans <| (segR (by decide) r_1895_1925).trans <| (segR (by decide) r_1925_1952).trans <| (segR (by decide) r_1952_1986).trans <| (segR (by decide) r_1986_2016).trans <| (segR (by decide) r_2016_2044).trans <| segR (by decide) r_2044_2075

end PackLean.D44.Octinoct.KC
