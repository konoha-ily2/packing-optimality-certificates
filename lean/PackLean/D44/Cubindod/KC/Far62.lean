-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f62 of the far segments 62 (v1.0.0 KR/Far62.lean), from the parts KR/Far62_q*.lean.
import PackLean.D44.Cubindod.KR.Far62_q0
import PackLean.D44.Cubindod.KR.Far62_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 56365 から歩 57263 まで（区間 30 本をつないだもの）。 -/
theorem f62 : (toks.drop 56365).foldl (wstepR P sbR) s_56365 = (toks.drop 57263).foldl (wstepR P sbR) s_57263 :=
  (segR (by decide) r_56365_56395).trans <| (segR (by decide) r_56395_56424).trans <| (segR (by decide) r_56424_56450).trans <| (segR (by decide) r_56450_56484).trans <| (segR (by decide) r_56484_56518).trans <| (segR (by decide) r_56518_56545).trans <| (segR (by decide) r_56545_56579).trans <| (segR (by decide) r_56579_56605).trans <| (segR (by decide) r_56605_56637).trans <| (segR (by decide) r_56637_56665).trans <| (segR (by decide) r_56665_56695).trans <| (segR (by decide) r_56695_56728).trans <| (segR (by decide) r_56728_56754).trans <| (segR (by decide) r_56754_56785).trans <| (segR (by decide) r_56785_56817).trans <| (segR (by decide) r_56817_56845).trans <| (segR (by decide) r_56845_56876).trans <| (segR (by decide) r_56876_56907).trans <| (segR (by decide) r_56907_56934).trans <| (segR (by decide) r_56934_56962).trans <| (segR (by decide) r_56962_56993).trans <| (segR (by decide) r_56993_57026).trans <| (segR (by decide) r_57026_57058).trans <| (segR (by decide) r_57058_57084).trans <| (segR (by decide) r_57084_57119).trans <| (segR (by decide) r_57119_57149).trans <| (segR (by decide) r_57149_57175).trans <| (segR (by decide) r_57175_57208).trans <| (segR (by decide) r_57208_57234).trans <| segR (by decide) r_57234_57263

end PackLean.D44.Cubindod.KC
