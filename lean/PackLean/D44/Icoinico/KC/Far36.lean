-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f36 of the far segments 36 (v1.0.0 KR/Far36.lean), from the parts KR/Far36_q*.lean.
import PackLean.D44.Icoinico.KR.Far36_q0
import PackLean.D44.Icoinico.KR.Far36_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 32604 から歩 33508 まで（区間 30 本をつないだもの）。 -/
theorem f36 : (toks.drop 32604).foldl (wstepR P sbR) s_32604 = (toks.drop 33508).foldl (wstepR P sbR) s_33508 :=
  (segR (by decide) r_32604_32632).trans <| (segR (by decide) r_32632_32661).trans <| (segR (by decide) r_32661_32695).trans <| (segR (by decide) r_32695_32724).trans <| (segR (by decide) r_32724_32757).trans <| (segR (by decide) r_32757_32786).trans <| (segR (by decide) r_32786_32815).trans <| (segR (by decide) r_32815_32846).trans <| (segR (by decide) r_32846_32877).trans <| (segR (by decide) r_32877_32905).trans <| (segR (by decide) r_32905_32937).trans <| (segR (by decide) r_32937_32967).trans <| (segR (by decide) r_32967_32995).trans <| (segR (by decide) r_32995_33024).trans <| (segR (by decide) r_33024_33054).trans <| (segR (by decide) r_33054_33081).trans <| (segR (by decide) r_33081_33116).trans <| (segR (by decide) r_33116_33147).trans <| (segR (by decide) r_33147_33177).trans <| (segR (by decide) r_33177_33205).trans <| (segR (by decide) r_33205_33233).trans <| (segR (by decide) r_33233_33266).trans <| (segR (by decide) r_33266_33298).trans <| (segR (by decide) r_33298_33325).trans <| (segR (by decide) r_33325_33353).trans <| (segR (by decide) r_33353_33388).trans <| (segR (by decide) r_33388_33415).trans <| (segR (by decide) r_33415_33443).trans <| (segR (by decide) r_33443_33479).trans <| segR (by decide) r_33479_33508

end PackLean.D44.Icoinico.KC
