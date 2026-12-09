-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f09 of the far segments 09 (v1.0.0 KR/Far09.lean), from the parts KR/Far09_q*.lean.
import PackLean.D44.Cubindod.KR.Far09_q0
import PackLean.D44.Cubindod.KR.Far09_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 8199 から歩 9099 まで（区間 30 本をつないだもの）。 -/
theorem f09 : (toks.drop 8199).foldl (wstepR P sbR) s_8199 = (toks.drop 9099).foldl (wstepR P sbR) s_9099 :=
  (segR (by decide) r_8199_8228).trans <| (segR (by decide) r_8228_8257).trans <| (segR (by decide) r_8257_8289).trans <| (segR (by decide) r_8289_8317).trans <| (segR (by decide) r_8317_8348).trans <| (segR (by decide) r_8348_8378).trans <| (segR (by decide) r_8378_8408).trans <| (segR (by decide) r_8408_8437).trans <| (segR (by decide) r_8437_8466).trans <| (segR (by decide) r_8466_8497).trans <| (segR (by decide) r_8497_8528).trans <| (segR (by decide) r_8528_8560).trans <| (segR (by decide) r_8560_8591).trans <| (segR (by decide) r_8591_8619).trans <| (segR (by decide) r_8619_8649).trans <| (segR (by decide) r_8649_8678).trans <| (segR (by decide) r_8678_8707).trans <| (segR (by decide) r_8707_8739).trans <| (segR (by decide) r_8739_8767).trans <| (segR (by decide) r_8767_8798).trans <| (segR (by decide) r_8798_8828).trans <| (segR (by decide) r_8828_8858).trans <| (segR (by decide) r_8858_8887).trans <| (segR (by decide) r_8887_8916).trans <| (segR (by decide) r_8916_8947).trans <| (segR (by decide) r_8947_8978).trans <| (segR (by decide) r_8978_9010).trans <| (segR (by decide) r_9010_9041).trans <| (segR (by decide) r_9041_9069).trans <| segR (by decide) r_9069_9099

end PackLean.D44.Cubindod.KC
