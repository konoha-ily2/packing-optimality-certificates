-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f71 of the far segments 71 (v1.0.0 KR/Far71.lean), from the parts KR/Far71_q*.lean.
import PackLean.D44.Cubindod.KR.Far71_q0
import PackLean.D44.Cubindod.KR.Far71_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 64469 から歩 65365 まで（区間 30 本をつないだもの）。 -/
theorem f71 : (toks.drop 64469).foldl (wstepR P sbR) s_64469 = (toks.drop 65365).foldl (wstepR P sbR) s_65365 :=
  (segR (by decide) r_64469_64497).trans <| (segR (by decide) r_64497_64531).trans <| (segR (by decide) r_64531_64561).trans <| (segR (by decide) r_64561_64590).trans <| (segR (by decide) r_64590_64617).trans <| (segR (by decide) r_64617_64645).trans <| (segR (by decide) r_64645_64679).trans <| (segR (by decide) r_64679_64707).trans <| (segR (by decide) r_64707_64738).trans <| (segR (by decide) r_64738_64768).trans <| (segR (by decide) r_64768_64796).trans <| (segR (by decide) r_64796_64830).trans <| (segR (by decide) r_64830_64858).trans <| (segR (by decide) r_64858_64888).trans <| (segR (by decide) r_64888_64917).trans <| (segR (by decide) r_64917_64949).trans <| (segR (by decide) r_64949_64975).trans <| (segR (by decide) r_64975_65007).trans <| (segR (by decide) r_65007_65033).trans <| (segR (by decide) r_65033_65067).trans <| (segR (by decide) r_65067_65095).trans <| (segR (by decide) r_65095_65125).trans <| (segR (by decide) r_65125_65152).trans <| (segR (by decide) r_65152_65187).trans <| (segR (by decide) r_65187_65219).trans <| (segR (by decide) r_65219_65248).trans <| (segR (by decide) r_65248_65280).trans <| (segR (by decide) r_65280_65304).trans <| (segR (by decide) r_65304_65336).trans <| segR (by decide) r_65336_65365

end PackLean.D44.Cubindod.KC
