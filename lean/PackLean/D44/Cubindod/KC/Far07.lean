-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f07 of the far segments 07 (v1.0.0 KR/Far07.lean), from the parts KR/Far07_q*.lean.
import PackLean.D44.Cubindod.KR.Far07_q0
import PackLean.D44.Cubindod.KR.Far07_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 6397 から歩 7297 まで（区間 30 本をつないだもの）。 -/
theorem f07 : (toks.drop 6397).foldl (wstepR P sbR) s_6397 = (toks.drop 7297).foldl (wstepR P sbR) s_7297 :=
  (segR (by decide) r_6397_6428).trans <| (segR (by decide) r_6428_6458).trans <| (segR (by decide) r_6458_6487).trans <| (segR (by decide) r_6487_6518).trans <| (segR (by decide) r_6518_6550).trans <| (segR (by decide) r_6550_6579).trans <| (segR (by decide) r_6579_6607).trans <| (segR (by decide) r_6607_6637).trans <| (segR (by decide) r_6637_6667).trans <| (segR (by decide) r_6667_6698).trans <| (segR (by decide) r_6698_6728).trans <| (segR (by decide) r_6728_6762).trans <| (segR (by decide) r_6762_6790).trans <| (segR (by decide) r_6790_6819).trans <| (segR (by decide) r_6819_6847).trans <| (segR (by decide) r_6847_6880).trans <| (segR (by decide) r_6880_6909).trans <| (segR (by decide) r_6909_6938).trans <| (segR (by decide) r_6938_6971).trans <| (segR (by decide) r_6971_6999).trans <| (segR (by decide) r_6999_7031).trans <| (segR (by decide) r_7031_7056).trans <| (segR (by decide) r_7056_7087).trans <| (segR (by decide) r_7087_7118).trans <| (segR (by decide) r_7118_7149).trans <| (segR (by decide) r_7149_7180).trans <| (segR (by decide) r_7180_7208).trans <| (segR (by decide) r_7208_7239).trans <| (segR (by decide) r_7239_7267).trans <| segR (by decide) r_7267_7297

end PackLean.D44.Cubindod.KC
