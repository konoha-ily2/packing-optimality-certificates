-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f02 of the far segments 02 (v1.0.0 KR/Far02.lean), from the parts KR/Far02_q*.lean.
import PackLean.D44.Octinoct.KR.Far02_q0
import PackLean.D44.Octinoct.KR.Far02_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 2075 から歩 3013 まで（区間 30 本をつないだもの）。 -/
theorem f02 : (toks.drop 2075).foldl (wstepR P sbR) s_2075 = (toks.drop 3013).foldl (wstepR P sbR) s_3013 :=
  (segR (by decide) r_2075_2105).trans <| (segR (by decide) r_2105_2135).trans <| (segR (by decide) r_2135_2165).trans <| (segR (by decide) r_2165_2196).trans <| (segR (by decide) r_2196_2226).trans <| (segR (by decide) r_2226_2257).trans <| (segR (by decide) r_2257_2284).trans <| (segR (by decide) r_2284_2312).trans <| (segR (by decide) r_2312_2345).trans <| (segR (by decide) r_2345_2375).trans <| (segR (by decide) r_2375_2404).trans <| (segR (by decide) r_2404_2434).trans <| (segR (by decide) r_2434_2469).trans <| (segR (by decide) r_2469_2508).trans <| (segR (by decide) r_2508_2542).trans <| (segR (by decide) r_2542_2575).trans <| (segR (by decide) r_2575_2604).trans <| (segR (by decide) r_2604_2643).trans <| (segR (by decide) r_2643_2676).trans <| (segR (by decide) r_2676_2706).trans <| (segR (by decide) r_2706_2736).trans <| (segR (by decide) r_2736_2764).trans <| (segR (by decide) r_2764_2792).trans <| (segR (by decide) r_2792_2830).trans <| (segR (by decide) r_2830_2858).trans <| (segR (by decide) r_2858_2892).trans <| (segR (by decide) r_2892_2920).trans <| (segR (by decide) r_2920_2951).trans <| (segR (by decide) r_2951_2984).trans <| segR (by decide) r_2984_3013

end PackLean.D44.Octinoct.KC
