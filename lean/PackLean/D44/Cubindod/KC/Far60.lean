-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f60 of the far segments 60 (v1.0.0 KR/Far60.lean), from the parts KR/Far60_q*.lean.
import PackLean.D44.Cubindod.KR.Far60_q0
import PackLean.D44.Cubindod.KR.Far60_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 54561 から歩 55465 まで（区間 30 本をつないだもの）。 -/
theorem f60 : (toks.drop 54561).foldl (wstepR P sbR) s_54561 = (toks.drop 55465).foldl (wstepR P sbR) s_55465 :=
  (segR (by decide) r_54561_54589).trans <| (segR (by decide) r_54589_54622).trans <| (segR (by decide) r_54622_54653).trans <| (segR (by decide) r_54653_54681).trans <| (segR (by decide) r_54681_54707).trans <| (segR (by decide) r_54707_54737).trans <| (segR (by decide) r_54737_54768).trans <| (segR (by decide) r_54768_54801).trans <| (segR (by decide) r_54801_54833).trans <| (segR (by decide) r_54833_54860).trans <| (segR (by decide) r_54860_54891).trans <| (segR (by decide) r_54891_54922).trans <| (segR (by decide) r_54922_54954).trans <| (segR (by decide) r_54954_54984).trans <| (segR (by decide) r_54984_55012).trans <| (segR (by decide) r_55012_55040).trans <| (segR (by decide) r_55040_55072).trans <| (segR (by decide) r_55072_55102).trans <| (segR (by decide) r_55102_55130).trans <| (segR (by decide) r_55130_55162).trans <| (segR (by decide) r_55162_55191).trans <| (segR (by decide) r_55191_55220).trans <| (segR (by decide) r_55220_55253).trans <| (segR (by decide) r_55253_55278).trans <| (segR (by decide) r_55278_55310).trans <| (segR (by decide) r_55310_55342).trans <| (segR (by decide) r_55342_55372).trans <| (segR (by decide) r_55372_55404).trans <| (segR (by decide) r_55404_55430).trans <| segR (by decide) r_55430_55465

end PackLean.D44.Cubindod.KC
