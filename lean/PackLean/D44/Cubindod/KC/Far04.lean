-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f04 of the far segments 04 (v1.0.0 KR/Far04.lean), from the parts KR/Far04_q*.lean.
import PackLean.D44.Cubindod.KR.Far04_q0
import PackLean.D44.Cubindod.KR.Far04_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 3699 から歩 4598 まで（区間 30 本をつないだもの）。 -/
theorem f04 : (toks.drop 3699).foldl (wstepR P sbR) s_3699 = (toks.drop 4598).foldl (wstepR P sbR) s_4598 :=
  (segR (by decide) r_3699_3728).trans <| (segR (by decide) r_3728_3760).trans <| (segR (by decide) r_3760_3788).trans <| (segR (by decide) r_3788_3820).trans <| (segR (by decide) r_3820_3846).trans <| (segR (by decide) r_3846_3878).trans <| (segR (by decide) r_3878_3908).trans <| (segR (by decide) r_3908_3939).trans <| (segR (by decide) r_3939_3970).trans <| (segR (by decide) r_3970_3998).trans <| (segR (by decide) r_3998_4029).trans <| (segR (by decide) r_4029_4059).trans <| (segR (by decide) r_4059_4088).trans <| (segR (by decide) r_4088_4118).trans <| (segR (by decide) r_4118_4147).trans <| (segR (by decide) r_4147_4178).trans <| (segR (by decide) r_4178_4209).trans <| (segR (by decide) r_4209_4237).trans <| (segR (by decide) r_4237_4268).trans <| (segR (by decide) r_4268_4299).trans <| (segR (by decide) r_4299_4327).trans <| (segR (by decide) r_4327_4356).trans <| (segR (by decide) r_4356_4387).trans <| (segR (by decide) r_4387_4419).trans <| (segR (by decide) r_4419_4446).trans <| (segR (by decide) r_4446_4479).trans <| (segR (by decide) r_4479_4509).trans <| (segR (by decide) r_4509_4541).trans <| (segR (by decide) r_4541_4567).trans <| segR (by decide) r_4567_4598

end PackLean.D44.Cubindod.KC
