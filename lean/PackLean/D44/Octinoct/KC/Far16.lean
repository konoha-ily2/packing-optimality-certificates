-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f16 of the far segments 16 (v1.0.0 KR/Far16.lean), from the parts KR/Far16_q*.lean.
import PackLean.D44.Octinoct.KR.Far16_q0
import PackLean.D44.Octinoct.KR.Far16_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 14849 から歩 15750 まで（区間 30 本をつないだもの）。 -/
theorem f16 : (toks.drop 14849).foldl (wstepR P sbR) s_14849 = (toks.drop 15750).foldl (wstepR P sbR) s_15750 :=
  (segR (by decide) r_14849_14883).trans <| (segR (by decide) r_14883_14911).trans <| (segR (by decide) r_14911_14942).trans <| (segR (by decide) r_14942_14969).trans <| (segR (by decide) r_14969_15002).trans <| (segR (by decide) r_15002_15031).trans <| (segR (by decide) r_15031_15059).trans <| (segR (by decide) r_15059_15089).trans <| (segR (by decide) r_15089_15121).trans <| (segR (by decide) r_15121_15150).trans <| (segR (by decide) r_15150_15179).trans <| (segR (by decide) r_15179_15208).trans <| (segR (by decide) r_15208_15238).trans <| (segR (by decide) r_15238_15270).trans <| (segR (by decide) r_15270_15302).trans <| (segR (by decide) r_15302_15331).trans <| (segR (by decide) r_15331_15360).trans <| (segR (by decide) r_15360_15390).trans <| (segR (by decide) r_15390_15419).trans <| (segR (by decide) r_15419_15452).trans <| (segR (by decide) r_15452_15481).trans <| (segR (by decide) r_15481_15510).trans <| (segR (by decide) r_15510_15539).trans <| (segR (by decide) r_15539_15571).trans <| (segR (by decide) r_15571_15601).trans <| (segR (by decide) r_15601_15628).trans <| (segR (by decide) r_15628_15656).trans <| (segR (by decide) r_15656_15689).trans <| (segR (by decide) r_15689_15720).trans <| segR (by decide) r_15720_15750

end PackLean.D44.Octinoct.KC
