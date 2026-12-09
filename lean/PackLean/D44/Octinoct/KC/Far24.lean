-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f24 of the far segments 24 (v1.0.0 KR/Far24.lean), from the parts KR/Far24_q*.lean.
import PackLean.D44.Octinoct.KR.Far24_q0
import PackLean.D44.Octinoct.KR.Far24_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 22164 から歩 23064 まで（区間 30 本をつないだもの）。 -/
theorem f24 : (toks.drop 22164).foldl (wstepR P sbR) s_22164 = (toks.drop 23064).foldl (wstepR P sbR) s_23064 :=
  (segR (by decide) r_22164_22195).trans <| (segR (by decide) r_22195_22225).trans <| (segR (by decide) r_22225_22255).trans <| (segR (by decide) r_22255_22287).trans <| (segR (by decide) r_22287_22319).trans <| (segR (by decide) r_22319_22344).trans <| (segR (by decide) r_22344_22376).trans <| (segR (by decide) r_22376_22407).trans <| (segR (by decide) r_22407_22437).trans <| (segR (by decide) r_22437_22467).trans <| (segR (by decide) r_22467_22496).trans <| (segR (by decide) r_22496_22524).trans <| (segR (by decide) r_22524_22557).trans <| (segR (by decide) r_22557_22584).trans <| (segR (by decide) r_22584_22615).trans <| (segR (by decide) r_22615_22643).trans <| (segR (by decide) r_22643_22675).trans <| (segR (by decide) r_22675_22705).trans <| (segR (by decide) r_22705_22733).trans <| (segR (by decide) r_22733_22766).trans <| (segR (by decide) r_22766_22796).trans <| (segR (by decide) r_22796_22824).trans <| (segR (by decide) r_22824_22857).trans <| (segR (by decide) r_22857_22885).trans <| (segR (by decide) r_22885_22913).trans <| (segR (by decide) r_22913_22947).trans <| (segR (by decide) r_22947_22973).trans <| (segR (by decide) r_22973_23005).trans <| (segR (by decide) r_23005_23036).trans <| segR (by decide) r_23036_23064

end PackLean.D44.Octinoct.KC
