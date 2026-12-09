-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f02 of the far segments 02 (v1.0.0 KR/Far02.lean), from the parts KR/Far02_q*.lean.
import PackLean.D44.Icoinico.KR.Far02_q0
import PackLean.D44.Icoinico.KR.Far02_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 1937 から歩 2898 まで（区間 30 本をつないだもの）。 -/
theorem f02 : (toks.drop 1937).foldl (wstepR P sbR) s_1937 = (toks.drop 2898).foldl (wstepR P sbR) s_2898 :=
  (segR (by decide) r_1937_1966).trans <| (segR (by decide) r_1966_1999).trans <| (segR (by decide) r_1999_2030).trans <| (segR (by decide) r_2030_2060).trans <| (segR (by decide) r_2060_2091).trans <| (segR (by decide) r_2091_2119).trans <| (segR (by decide) r_2119_2150).trans <| (segR (by decide) r_2150_2179).trans <| (segR (by decide) r_2179_2209).trans <| (segR (by decide) r_2209_2238).trans <| (segR (by decide) r_2238_2269).trans <| (segR (by decide) r_2269_2301).trans <| (segR (by decide) r_2301_2329).trans <| (segR (by decide) r_2329_2358).trans <| (segR (by decide) r_2358_2388).trans <| (segR (by decide) r_2388_2418).trans <| (segR (by decide) r_2418_2449).trans <| (segR (by decide) r_2449_2478).trans <| (segR (by decide) r_2478_2508).trans <| (segR (by decide) r_2508_2536).trans <| (segR (by decide) r_2536_2596).trans <| (segR (by decide) r_2596_2633).trans <| (segR (by decide) r_2633_2664).trans <| (segR (by decide) r_2664_2701).trans <| (segR (by decide) r_2701_2739).trans <| (segR (by decide) r_2739_2773).trans <| (segR (by decide) r_2773_2808).trans <| (segR (by decide) r_2808_2839).trans <| (segR (by decide) r_2839_2869).trans <| segR (by decide) r_2869_2898

end PackLean.D44.Icoinico.KC
