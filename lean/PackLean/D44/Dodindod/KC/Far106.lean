-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f106 of the far segments 106 (v1.0.0 KR/Far106.lean), from the parts KR/Far106_q*.lean.
import PackLean.D44.Dodindod.KR.Far106_q0
import PackLean.D44.Dodindod.KR.Far106_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 99138 から歩 100032 まで（区間 30 本をつないだもの）。 -/
theorem f106 : (toks.drop 99138).foldl (wstepR P sbR) s_99138 = (toks.drop 100032).foldl (wstepR P sbR) s_100032 :=
  (segR (by decide) r_99138_99171).trans <| (segR (by decide) r_99171_99197).trans <| (segR (by decide) r_99197_99230).trans <| (segR (by decide) r_99230_99261).trans <| (segR (by decide) r_99261_99286).trans <| (segR (by decide) r_99286_99316).trans <| (segR (by decide) r_99316_99348).trans <| (segR (by decide) r_99348_99377).trans <| (segR (by decide) r_99377_99407).trans <| (segR (by decide) r_99407_99438).trans <| (segR (by decide) r_99438_99463).trans <| (segR (by decide) r_99463_99499).trans <| (segR (by decide) r_99499_99531).trans <| (segR (by decide) r_99531_99559).trans <| (segR (by decide) r_99559_99589).trans <| (segR (by decide) r_99589_99620).trans <| (segR (by decide) r_99620_99647).trans <| (segR (by decide) r_99647_99677).trans <| (segR (by decide) r_99677_99707).trans <| (segR (by decide) r_99707_99737).trans <| (segR (by decide) r_99737_99765).trans <| (segR (by decide) r_99765_99796).trans <| (segR (by decide) r_99796_99824).trans <| (segR (by decide) r_99824_99858).trans <| (segR (by decide) r_99858_99886).trans <| (segR (by decide) r_99886_99916).trans <| (segR (by decide) r_99916_99944).trans <| (segR (by decide) r_99944_99976).trans <| (segR (by decide) r_99976_100004).trans <| segR (by decide) r_100004_100032

end PackLean.D44.Dodindod.KC
