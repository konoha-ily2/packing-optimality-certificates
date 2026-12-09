-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f99 of the far segments 99 (v1.0.0 KR/Far99.lean), from the parts KR/Far99_q*.lean.
import PackLean.D44.Cubindod.KR.Far99_q0
import PackLean.D44.Cubindod.KR.Far99_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 89817 から歩 90703 まで（区間 30 本をつないだもの）。 -/
theorem f99 : (toks.drop 89817).foldl (wstepR P sbR) s_89817 = (toks.drop 90703).foldl (wstepR P sbR) s_90703 :=
  (segR (by decide) r_89817_89845).trans <| (segR (by decide) r_89845_89874).trans <| (segR (by decide) r_89874_89905).trans <| (segR (by decide) r_89905_89932).trans <| (segR (by decide) r_89932_89961).trans <| (segR (by decide) r_89961_89995).trans <| (segR (by decide) r_89995_90025).trans <| (segR (by decide) r_90025_90050).trans <| (segR (by decide) r_90050_90083).trans <| (segR (by decide) r_90083_90113).trans <| (segR (by decide) r_90113_90140).trans <| (segR (by decide) r_90140_90167).trans <| (segR (by decide) r_90167_90203).trans <| (segR (by decide) r_90203_90230).trans <| (segR (by decide) r_90230_90261).trans <| (segR (by decide) r_90261_90291).trans <| (segR (by decide) r_90291_90319).trans <| (segR (by decide) r_90319_90347).trans <| (segR (by decide) r_90347_90374).trans <| (segR (by decide) r_90374_90411).trans <| (segR (by decide) r_90411_90439).trans <| (segR (by decide) r_90439_90467).trans <| (segR (by decide) r_90467_90496).trans <| (segR (by decide) r_90496_90524).trans <| (segR (by decide) r_90524_90556).trans <| (segR (by decide) r_90556_90583).trans <| (segR (by decide) r_90583_90612).trans <| (segR (by decide) r_90612_90646).trans <| (segR (by decide) r_90646_90676).trans <| segR (by decide) r_90676_90703

end PackLean.D44.Cubindod.KC
