-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f02 of the far segments 02 (v1.0.0 KR/Far02.lean), from the parts KR/Far02_q*.lean.
import PackLean.D44.Dodindod.KR.Far02_q0
import PackLean.D44.Dodindod.KR.Far02_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 2088 から歩 3027 まで（区間 30 本をつないだもの）。 -/
theorem f02 : (toks.drop 2088).foldl (wstepR P sbR) s_2088 = (toks.drop 3027).foldl (wstepR P sbR) s_3027 :=
  (segR (by decide) r_2088_2118).trans <| (segR (by decide) r_2118_2149).trans <| (segR (by decide) r_2149_2178).trans <| (segR (by decide) r_2178_2208).trans <| (segR (by decide) r_2208_2238).trans <| (segR (by decide) r_2238_2268).trans <| (segR (by decide) r_2268_2298).trans <| (segR (by decide) r_2298_2330).trans <| (segR (by decide) r_2330_2369).trans <| (segR (by decide) r_2369_2404).trans <| (segR (by decide) r_2404_2436).trans <| (segR (by decide) r_2436_2466).trans <| (segR (by decide) r_2466_2496).trans <| (segR (by decide) r_2496_2528).trans <| (segR (by decide) r_2528_2557).trans <| (segR (by decide) r_2557_2586).trans <| (segR (by decide) r_2586_2618).trans <| (segR (by decide) r_2618_2647).trans <| (segR (by decide) r_2647_2678).trans <| (segR (by decide) r_2678_2706).trans <| (segR (by decide) r_2706_2736).trans <| (segR (by decide) r_2736_2766).trans <| (segR (by decide) r_2766_2795).trans <| (segR (by decide) r_2795_2829).trans <| (segR (by decide) r_2829_2866).trans <| (segR (by decide) r_2866_2899).trans <| (segR (by decide) r_2899_2939).trans <| (segR (by decide) r_2939_2969).trans <| (segR (by decide) r_2969_2997).trans <| segR (by decide) r_2997_3027

end PackLean.D44.Dodindod.KC
