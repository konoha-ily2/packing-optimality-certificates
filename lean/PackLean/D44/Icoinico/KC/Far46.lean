-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f46 of the far segments 46 (v1.0.0 KR/Far46.lean), from the parts KR/Far46_q*.lean.
import PackLean.D44.Icoinico.KR.Far46_q0
import PackLean.D44.Icoinico.KR.Far46_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 41957 から歩 42854 まで（区間 30 本をつないだもの）。 -/
theorem f46 : (toks.drop 41957).foldl (wstepR P sbR) s_41957 = (toks.drop 42854).foldl (wstepR P sbR) s_42854 :=
  (segR (by decide) r_41957_41985).trans <| (segR (by decide) r_41985_42015).trans <| (segR (by decide) r_42015_42047).trans <| (segR (by decide) r_42047_42075).trans <| (segR (by decide) r_42075_42104).trans <| (segR (by decide) r_42104_42135).trans <| (segR (by decide) r_42135_42163).trans <| (segR (by decide) r_42163_42194).trans <| (segR (by decide) r_42194_42225).trans <| (segR (by decide) r_42225_42254).trans <| (segR (by decide) r_42254_42284).trans <| (segR (by decide) r_42284_42313).trans <| (segR (by decide) r_42313_42344).trans <| (segR (by decide) r_42344_42373).trans <| (segR (by decide) r_42373_42402).trans <| (segR (by decide) r_42402_42436).trans <| (segR (by decide) r_42436_42466).trans <| (segR (by decide) r_42466_42494).trans <| (segR (by decide) r_42494_42525).trans <| (segR (by decide) r_42525_42554).trans <| (segR (by decide) r_42554_42585).trans <| (segR (by decide) r_42585_42615).trans <| (segR (by decide) r_42615_42645).trans <| (segR (by decide) r_42645_42676).trans <| (segR (by decide) r_42676_42705).trans <| (segR (by decide) r_42705_42737).trans <| (segR (by decide) r_42737_42765).trans <| (segR (by decide) r_42765_42794).trans <| (segR (by decide) r_42794_42824).trans <| segR (by decide) r_42824_42854

end PackLean.D44.Icoinico.KC
