-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f94 of the far segments 94 (v1.0.0 KR/Far94.lean), from the parts KR/Far94_q*.lean.
import PackLean.D44.Dodindod.KR.Far94_q0
import PackLean.D44.Dodindod.KR.Far94_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 87870 から歩 88901 まで（区間 30 本をつないだもの）。 -/
theorem f94 : (toks.drop 87870).foldl (wstepR P sbR) s_87870 = (toks.drop 88901).foldl (wstepR P sbR) s_88901 :=
  (segR (by decide) r_87870_87911).trans <| (segR (by decide) r_87911_87940).trans <| (segR (by decide) r_87940_87971).trans <| (segR (by decide) r_87971_88001).trans <| (segR (by decide) r_88001_88032).trans <| (segR (by decide) r_88032_88061).trans <| (segR (by decide) r_88061_88092).trans <| (segR (by decide) r_88092_88121).trans <| (segR (by decide) r_88121_88154).trans <| (segR (by decide) r_88154_88183).trans <| (segR (by decide) r_88183_88210).trans <| (segR (by decide) r_88210_88239).trans <| (segR (by decide) r_88239_88282).trans <| (segR (by decide) r_88282_88307).trans <| (segR (by decide) r_88307_88339).trans <| (segR (by decide) r_88339_88393).trans <| (segR (by decide) r_88393_88434).trans <| (segR (by decide) r_88434_88478).trans <| (segR (by decide) r_88478_88519).trans <| (segR (by decide) r_88519_88548).trans <| (segR (by decide) r_88548_88576).trans <| (segR (by decide) r_88576_88605).trans <| (segR (by decide) r_88605_88635).trans <| (segR (by decide) r_88635_88669).trans <| (segR (by decide) r_88669_88706).trans <| (segR (by decide) r_88706_88737).trans <| (segR (by decide) r_88737_88786).trans <| (segR (by decide) r_88786_88817).trans <| (segR (by decide) r_88817_88857).trans <| segR (by decide) r_88857_88901

end PackLean.D44.Dodindod.KC
