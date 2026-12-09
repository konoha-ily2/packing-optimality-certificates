-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f14 of the far segments 14 (v1.0.0 KR/Far14.lean), from the parts KR/Far14_q*.lean.
import PackLean.D44.Octinoct.KR.Far14_q0
import PackLean.D44.Octinoct.KR.Far14_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 13048 から歩 13946 まで（区間 30 本をつないだもの）。 -/
theorem f14 : (toks.drop 13048).foldl (wstepR P sbR) s_13048 = (toks.drop 13946).foldl (wstepR P sbR) s_13946 :=
  (segR (by decide) r_13048_13078).trans <| (segR (by decide) r_13078_13110).trans <| (segR (by decide) r_13110_13138).trans <| (segR (by decide) r_13138_13165).trans <| (segR (by decide) r_13165_13196).trans <| (segR (by decide) r_13196_13228).trans <| (segR (by decide) r_13228_13256).trans <| (segR (by decide) r_13256_13287).trans <| (segR (by decide) r_13287_13317).trans <| (segR (by decide) r_13317_13347).trans <| (segR (by decide) r_13347_13377).trans <| (segR (by decide) r_13377_13407).trans <| (segR (by decide) r_13407_13437).trans <| (segR (by decide) r_13437_13467).trans <| (segR (by decide) r_13467_13495).trans <| (segR (by decide) r_13495_13527).trans <| (segR (by decide) r_13527_13557).trans <| (segR (by decide) r_13557_13589).trans <| (segR (by decide) r_13589_13618).trans <| (segR (by decide) r_13618_13646).trans <| (segR (by decide) r_13646_13679).trans <| (segR (by decide) r_13679_13705).trans <| (segR (by decide) r_13705_13734).trans <| (segR (by decide) r_13734_13767).trans <| (segR (by decide) r_13767_13796).trans <| (segR (by decide) r_13796_13827).trans <| (segR (by decide) r_13827_13856).trans <| (segR (by decide) r_13856_13885).trans <| (segR (by decide) r_13885_13915).trans <| segR (by decide) r_13915_13946

end PackLean.D44.Octinoct.KC
