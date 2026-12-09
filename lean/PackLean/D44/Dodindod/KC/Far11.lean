-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f11 of the far segments 11 (v1.0.0 KR/Far11.lean), from the parts KR/Far11_q*.lean.
import PackLean.D44.Dodindod.KR.Far11_q0
import PackLean.D44.Dodindod.KR.Far11_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 10406 から歩 11303 まで（区間 30 本をつないだもの）。 -/
theorem f11 : (toks.drop 10406).foldl (wstepR P sbR) s_10406 = (toks.drop 11303).foldl (wstepR P sbR) s_11303 :=
  (segR (by decide) r_10406_10437).trans <| (segR (by decide) r_10437_10467).trans <| (segR (by decide) r_10467_10497).trans <| (segR (by decide) r_10497_10523).trans <| (segR (by decide) r_10523_10555).trans <| (segR (by decide) r_10555_10583).trans <| (segR (by decide) r_10583_10616).trans <| (segR (by decide) r_10616_10644).trans <| (segR (by decide) r_10644_10676).trans <| (segR (by decide) r_10676_10706).trans <| (segR (by decide) r_10706_10734).trans <| (segR (by decide) r_10734_10765).trans <| (segR (by decide) r_10765_10798).trans <| (segR (by decide) r_10798_10826).trans <| (segR (by decide) r_10826_10857).trans <| (segR (by decide) r_10857_10884).trans <| (segR (by decide) r_10884_10916).trans <| (segR (by decide) r_10916_10945).trans <| (segR (by decide) r_10945_10974).trans <| (segR (by decide) r_10974_11006).trans <| (segR (by decide) r_11006_11033).trans <| (segR (by decide) r_11033_11064).trans <| (segR (by decide) r_11064_11097).trans <| (segR (by decide) r_11097_11127).trans <| (segR (by decide) r_11127_11156).trans <| (segR (by decide) r_11156_11185).trans <| (segR (by decide) r_11185_11217).trans <| (segR (by decide) r_11217_11246).trans <| (segR (by decide) r_11246_11278).trans <| segR (by decide) r_11278_11303

end PackLean.D44.Dodindod.KC
