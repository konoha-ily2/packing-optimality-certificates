-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f36 of the far segments 36 (v1.0.0 KR/Far36.lean), from the parts KR/Far36_q*.lean.
import PackLean.D44.Dodindod.KR.Far36_q0
import PackLean.D44.Dodindod.KR.Far36_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 33966 から歩 35100 まで（区間 30 本をつないだもの）。 -/
theorem f36 : (toks.drop 33966).foldl (wstepR P sbR) s_33966 = (toks.drop 35100).foldl (wstepR P sbR) s_35100 :=
  (segR (by decide) r_33966_33998).trans <| (segR (by decide) r_33998_34032).trans <| (segR (by decide) r_34032_34064).trans <| (segR (by decide) r_34064_34106).trans <| (segR (by decide) r_34106_34139).trans <| (segR (by decide) r_34139_34178).trans <| (segR (by decide) r_34178_34209).trans <| (segR (by decide) r_34209_34241).trans <| (segR (by decide) r_34241_34278).trans <| (segR (by decide) r_34278_34312).trans <| (segR (by decide) r_34312_34375).trans <| (segR (by decide) r_34375_34440).trans <| (segR (by decide) r_34440_34488).trans <| (segR (by decide) r_34488_34542).trans <| (segR (by decide) r_34542_34596).trans <| (segR (by decide) r_34596_34635).trans <| (segR (by decide) r_34635_34670).trans <| (segR (by decide) r_34670_34704).trans <| (segR (by decide) r_34704_34735).trans <| (segR (by decide) r_34735_34764).trans <| (segR (by decide) r_34764_34795).trans <| (segR (by decide) r_34795_34822).trans <| (segR (by decide) r_34822_34853).trans <| (segR (by decide) r_34853_34883).trans <| (segR (by decide) r_34883_34922).trans <| (segR (by decide) r_34922_34958).trans <| (segR (by decide) r_34958_35000).trans <| (segR (by decide) r_35000_35038).trans <| (segR (by decide) r_35038_35069).trans <| segR (by decide) r_35069_35100

end PackLean.D44.Dodindod.KC
