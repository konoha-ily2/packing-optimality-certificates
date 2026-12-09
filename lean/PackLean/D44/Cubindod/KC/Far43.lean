-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f43 of the far segments 43 (v1.0.0 KR/Far43.lean), from the parts KR/Far43_q*.lean.
import PackLean.D44.Cubindod.KR.Far43_q0
import PackLean.D44.Cubindod.KR.Far43_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 39098 から歩 40016 まで（区間 30 本をつないだもの）。 -/
theorem f43 : (toks.drop 39098).foldl (wstepR P sbR) s_39098 = (toks.drop 40016).foldl (wstepR P sbR) s_40016 :=
  (segR (by decide) r_39098_39128).trans <| (segR (by decide) r_39128_39159).trans <| (segR (by decide) r_39159_39190).trans <| (segR (by decide) r_39190_39220).trans <| (segR (by decide) r_39220_39250).trans <| (segR (by decide) r_39250_39282).trans <| (segR (by decide) r_39282_39311).trans <| (segR (by decide) r_39311_39340).trans <| (segR (by decide) r_39340_39368).trans <| (segR (by decide) r_39368_39398).trans <| (segR (by decide) r_39398_39425).trans <| (segR (by decide) r_39425_39454).trans <| (segR (by decide) r_39454_39483).trans <| (segR (by decide) r_39483_39513).trans <| (segR (by decide) r_39513_39540).trans <| (segR (by decide) r_39540_39569).trans <| (segR (by decide) r_39569_39598).trans <| (segR (by decide) r_39598_39628).trans <| (segR (by decide) r_39628_39655).trans <| (segR (by decide) r_39655_39684).trans <| (segR (by decide) r_39684_39713).trans <| (segR (by decide) r_39713_39743).trans <| (segR (by decide) r_39743_39770).trans <| (segR (by decide) r_39770_39799).trans <| (segR (by decide) r_39799_39831).trans <| (segR (by decide) r_39831_39860).trans <| (segR (by decide) r_39860_39891).trans <| (segR (by decide) r_39891_39923).trans <| (segR (by decide) r_39923_39960).trans <| segR (by decide) r_39960_40016

end PackLean.D44.Cubindod.KC
