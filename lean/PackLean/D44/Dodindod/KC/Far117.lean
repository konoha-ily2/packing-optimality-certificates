-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f117 of the far segments 117 (v1.0.0 KR/Far117.lean), from the parts KR/Far117_q*.lean.
import PackLean.D44.Dodindod.KR.Far117_q0
import PackLean.D44.Dodindod.KR.Far117_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 109191 から歩 110239 まで（区間 30 本をつないだもの）。 -/
theorem f117 : (toks.drop 109191).foldl (wstepR P sbR) s_109191 = (toks.drop 110239).foldl (wstepR P sbR) s_110239 :=
  (segR (by decide) r_109191_109220).trans <| (segR (by decide) r_109220_109249).trans <| (segR (by decide) r_109249_109278).trans <| (segR (by decide) r_109278_109311).trans <| (segR (by decide) r_109311_109340).trans <| (segR (by decide) r_109340_109370).trans <| (segR (by decide) r_109370_109402).trans <| (segR (by decide) r_109402_109428).trans <| (segR (by decide) r_109428_109460).trans <| (segR (by decide) r_109460_109488).trans <| (segR (by decide) r_109488_109520).trans <| (segR (by decide) r_109520_109561).trans <| (segR (by decide) r_109561_109596).trans <| (segR (by decide) r_109596_109626).trans <| (segR (by decide) r_109626_109662).trans <| (segR (by decide) r_109662_109709).trans <| (segR (by decide) r_109709_109756).trans <| (segR (by decide) r_109756_109789).trans <| (segR (by decide) r_109789_109826).trans <| (segR (by decide) r_109826_109879).trans <| (segR (by decide) r_109879_109923).trans <| (segR (by decide) r_109923_109975).trans <| (segR (by decide) r_109975_110031).trans <| (segR (by decide) r_110031_110064).trans <| (segR (by decide) r_110064_110093).trans <| (segR (by decide) r_110093_110121).trans <| (segR (by decide) r_110121_110156).trans <| (segR (by decide) r_110156_110183).trans <| (segR (by decide) r_110183_110211).trans <| segR (by decide) r_110211_110239

end PackLean.D44.Dodindod.KC
