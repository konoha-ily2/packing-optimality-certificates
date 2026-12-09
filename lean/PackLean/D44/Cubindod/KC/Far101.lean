-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f101 of the far segments 101 (v1.0.0 KR/Far101.lean), from the parts KR/Far101_q*.lean.
import PackLean.D44.Cubindod.KR.Far101_q0
import PackLean.D44.Cubindod.KR.Far101_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 91591 から歩 92481 まで（区間 30 本をつないだもの）。 -/
theorem f101 : (toks.drop 91591).foldl (wstepR P sbR) s_91591 = (toks.drop 92481).foldl (wstepR P sbR) s_92481 :=
  (segR (by decide) r_91591_91619).trans <| (segR (by decide) r_91619_91651).trans <| (segR (by decide) r_91651_91678).trans <| (segR (by decide) r_91678_91707).trans <| (segR (by decide) r_91707_91741).trans <| (segR (by decide) r_91741_91771).trans <| (segR (by decide) r_91771_91798).trans <| (segR (by decide) r_91798_91828).trans <| (segR (by decide) r_91828_91861).trans <| (segR (by decide) r_91861_91886).trans <| (segR (by decide) r_91886_91912).trans <| (segR (by decide) r_91912_91947).trans <| (segR (by decide) r_91947_91975).trans <| (segR (by decide) r_91975_92008).trans <| (segR (by decide) r_92008_92033).trans <| (segR (by decide) r_92033_92068).trans <| (segR (by decide) r_92068_92094).trans <| (segR (by decide) r_92094_92122).trans <| (segR (by decide) r_92122_92149).trans <| (segR (by decide) r_92149_92184).trans <| (segR (by decide) r_92184_92214).trans <| (segR (by decide) r_92214_92243).trans <| (segR (by decide) r_92243_92272).trans <| (segR (by decide) r_92272_92303).trans <| (segR (by decide) r_92303_92330).trans <| (segR (by decide) r_92330_92357).trans <| (segR (by decide) r_92357_92393).trans <| (segR (by decide) r_92393_92420).trans <| (segR (by decide) r_92420_92451).trans <| segR (by decide) r_92451_92481

end PackLean.D44.Cubindod.KC
