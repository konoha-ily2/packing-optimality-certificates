-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f17 of the far segments 17 (v1.0.0 KR/Far17.lean), from the parts KR/Far17_q*.lean.
import PackLean.D44.Cubindod.KR.Far17_q0
import PackLean.D44.Cubindod.KR.Far17_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 15466 から歩 16367 まで（区間 30 本をつないだもの）。 -/
theorem f17 : (toks.drop 15466).foldl (wstepR P sbR) s_15466 = (toks.drop 16367).foldl (wstepR P sbR) s_16367 :=
  (segR (by decide) r_15466_15495).trans <| (segR (by decide) r_15495_15526).trans <| (segR (by decide) r_15526_15561).trans <| (segR (by decide) r_15561_15589).trans <| (segR (by decide) r_15589_15616).trans <| (segR (by decide) r_15616_15644).trans <| (segR (by decide) r_15644_15676).trans <| (segR (by decide) r_15676_15706).trans <| (segR (by decide) r_15706_15736).trans <| (segR (by decide) r_15736_15766).trans <| (segR (by decide) r_15766_15795).trans <| (segR (by decide) r_15795_15825).trans <| (segR (by decide) r_15825_15853).trans <| (segR (by decide) r_15853_15886).trans <| (segR (by decide) r_15886_15920).trans <| (segR (by decide) r_15920_15948).trans <| (segR (by decide) r_15948_15978).trans <| (segR (by decide) r_15978_16010).trans <| (segR (by decide) r_16010_16037).trans <| (segR (by decide) r_16037_16072).trans <| (segR (by decide) r_16072_16099).trans <| (segR (by decide) r_16099_16128).trans <| (segR (by decide) r_16128_16160).trans <| (segR (by decide) r_16160_16190).trans <| (segR (by decide) r_16190_16221).trans <| (segR (by decide) r_16221_16248).trans <| (segR (by decide) r_16248_16277).trans <| (segR (by decide) r_16277_16307).trans <| (segR (by decide) r_16307_16334).trans <| segR (by decide) r_16334_16367

end PackLean.D44.Cubindod.KC
