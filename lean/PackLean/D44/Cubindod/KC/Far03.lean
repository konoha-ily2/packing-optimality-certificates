-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f03 of the far segments 03 (v1.0.0 KR/Far03.lean), from the parts KR/Far03_q*.lean.
import PackLean.D44.Cubindod.KR.Far03_q0
import PackLean.D44.Cubindod.KR.Far03_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 2798 から歩 3699 まで（区間 30 本をつないだもの）。 -/
theorem f03 : (toks.drop 2798).foldl (wstepR P sbR) s_2798 = (toks.drop 3699).foldl (wstepR P sbR) s_3699 :=
  (segR (by decide) r_2798_2829).trans <| (segR (by decide) r_2829_2859).trans <| (segR (by decide) r_2859_2888).trans <| (segR (by decide) r_2888_2917).trans <| (segR (by decide) r_2917_2947).trans <| (segR (by decide) r_2947_2977).trans <| (segR (by decide) r_2977_3009).trans <| (segR (by decide) r_3009_3039).trans <| (segR (by decide) r_3039_3068).trans <| (segR (by decide) r_3068_3099).trans <| (segR (by decide) r_3099_3127).trans <| (segR (by decide) r_3127_3157).trans <| (segR (by decide) r_3157_3189).trans <| (segR (by decide) r_3189_3217).trans <| (segR (by decide) r_3217_3248).trans <| (segR (by decide) r_3248_3278).trans <| (segR (by decide) r_3278_3307).trans <| (segR (by decide) r_3307_3340).trans <| (segR (by decide) r_3340_3367).trans <| (segR (by decide) r_3367_3397).trans <| (segR (by decide) r_3397_3426).trans <| (segR (by decide) r_3426_3459).trans <| (segR (by decide) r_3459_3488).trans <| (segR (by decide) r_3488_3520).trans <| (segR (by decide) r_3520_3549).trans <| (segR (by decide) r_3549_3578).trans <| (segR (by decide) r_3578_3610).trans <| (segR (by decide) r_3610_3636).trans <| (segR (by decide) r_3636_3668).trans <| segR (by decide) r_3668_3699

end PackLean.D44.Cubindod.KC
