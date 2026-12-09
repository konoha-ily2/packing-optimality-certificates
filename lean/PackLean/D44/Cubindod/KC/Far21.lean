-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f21 of the far segments 21 (v1.0.0 KR/Far21.lean), from the parts KR/Far21_q*.lean.
import PackLean.D44.Cubindod.KR.Far21_q0
import PackLean.D44.Cubindod.KR.Far21_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 19075 から歩 19978 まで（区間 30 本をつないだもの）。 -/
theorem f21 : (toks.drop 19075).foldl (wstepR P sbR) s_19075 = (toks.drop 19978).foldl (wstepR P sbR) s_19978 :=
  (segR (by decide) r_19075_19105).trans <| (segR (by decide) r_19105_19136).trans <| (segR (by decide) r_19136_19164).trans <| (segR (by decide) r_19164_19193).trans <| (segR (by decide) r_19193_19225).trans <| (segR (by decide) r_19225_19251).trans <| (segR (by decide) r_19251_19285).trans <| (segR (by decide) r_19285_19311).trans <| (segR (by decide) r_19311_19345).trans <| (segR (by decide) r_19345_19375).trans <| (segR (by decide) r_19375_19407).trans <| (segR (by decide) r_19407_19434).trans <| (segR (by decide) r_19434_19469).trans <| (segR (by decide) r_19469_19496).trans <| (segR (by decide) r_19496_19525).trans <| (segR (by decide) r_19525_19557).trans <| (segR (by decide) r_19557_19587).trans <| (segR (by decide) r_19587_19618).trans <| (segR (by decide) r_19618_19645).trans <| (segR (by decide) r_19645_19674).trans <| (segR (by decide) r_19674_19704).trans <| (segR (by decide) r_19704_19731).trans <| (segR (by decide) r_19731_19764).trans <| (segR (by decide) r_19764_19792).trans <| (segR (by decide) r_19792_19827).trans <| (segR (by decide) r_19827_19857).trans <| (segR (by decide) r_19857_19888).trans <| (segR (by decide) r_19888_19916).trans <| (segR (by decide) r_19916_19948).trans <| segR (by decide) r_19948_19978

end PackLean.D44.Cubindod.KC
