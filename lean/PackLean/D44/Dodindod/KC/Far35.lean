-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f35 of the far segments 35 (v1.0.0 KR/Far35.lean), from the parts KR/Far35_q*.lean.
import PackLean.D44.Dodindod.KR.Far35_q0
import PackLean.D44.Dodindod.KR.Far35_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 33019 から歩 33966 まで（区間 30 本をつないだもの）。 -/
theorem f35 : (toks.drop 33019).foldl (wstepR P sbR) s_33019 = (toks.drop 33966).foldl (wstepR P sbR) s_33966 :=
  (segR (by decide) r_33019_33049).trans <| (segR (by decide) r_33049_33080).trans <| (segR (by decide) r_33080_33108).trans <| (segR (by decide) r_33108_33147).trans <| (segR (by decide) r_33147_33181).trans <| (segR (by decide) r_33181_33210).trans <| (segR (by decide) r_33210_33243).trans <| (segR (by decide) r_33243_33277).trans <| (segR (by decide) r_33277_33307).trans <| (segR (by decide) r_33307_33336).trans <| (segR (by decide) r_33336_33367).trans <| (segR (by decide) r_33367_33397).trans <| (segR (by decide) r_33397_33423).trans <| (segR (by decide) r_33423_33458).trans <| (segR (by decide) r_33458_33485).trans <| (segR (by decide) r_33485_33514).trans <| (segR (by decide) r_33514_33545).trans <| (segR (by decide) r_33545_33575).trans <| (segR (by decide) r_33575_33605).trans <| (segR (by decide) r_33605_33638).trans <| (segR (by decide) r_33638_33670).trans <| (segR (by decide) r_33670_33698).trans <| (segR (by decide) r_33698_33727).trans <| (segR (by decide) r_33727_33757).trans <| (segR (by decide) r_33757_33787).trans <| (segR (by decide) r_33787_33820).trans <| (segR (by decide) r_33820_33850).trans <| (segR (by decide) r_33850_33893).trans <| (segR (by decide) r_33893_33937).trans <| segR (by decide) r_33937_33966

end PackLean.D44.Dodindod.KC
