-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f61 of the far segments 61 (v1.0.0 KR/Far61.lean), from the parts KR/Far61_q*.lean.
import PackLean.D44.Cubindod.KR.Far61_q0
import PackLean.D44.Cubindod.KR.Far61_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 55465 から歩 56365 まで（区間 30 本をつないだもの）。 -/
theorem f61 : (toks.drop 55465).foldl (wstepR P sbR) s_55465 = (toks.drop 56365).foldl (wstepR P sbR) s_56365 :=
  (segR (by decide) r_55465_55496).trans <| (segR (by decide) r_55496_55522).trans <| (segR (by decide) r_55522_55550).trans <| (segR (by decide) r_55550_55580).trans <| (segR (by decide) r_55580_55610).trans <| (segR (by decide) r_55610_55643).trans <| (segR (by decide) r_55643_55675).trans <| (segR (by decide) r_55675_55702).trans <| (segR (by decide) r_55702_55733).trans <| (segR (by decide) r_55733_55764).trans <| (segR (by decide) r_55764_55796).trans <| (segR (by decide) r_55796_55826).trans <| (segR (by decide) r_55826_55854).trans <| (segR (by decide) r_55854_55882).trans <| (segR (by decide) r_55882_55914).trans <| (segR (by decide) r_55914_55944).trans <| (segR (by decide) r_55944_55972).trans <| (segR (by decide) r_55972_56003).trans <| (segR (by decide) r_56003_56032).trans <| (segR (by decide) r_56032_56066).trans <| (segR (by decide) r_56066_56092).trans <| (segR (by decide) r_56092_56121).trans <| (segR (by decide) r_56121_56152).trans <| (segR (by decide) r_56152_56182).trans <| (segR (by decide) r_56182_56215).trans <| (segR (by decide) r_56215_56246).trans <| (segR (by decide) r_56246_56273).trans <| (segR (by decide) r_56273_56304).trans <| (segR (by decide) r_56304_56336).trans <| segR (by decide) r_56336_56365

end PackLean.D44.Cubindod.KC
