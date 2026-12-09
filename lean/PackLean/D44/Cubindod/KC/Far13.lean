-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f13 of the far segments 13 (v1.0.0 KR/Far13.lean), from the parts KR/Far13_q*.lean.
import PackLean.D44.Cubindod.KR.Far13_q0
import PackLean.D44.Cubindod.KR.Far13_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 11826 から歩 12764 まで（区間 30 本をつないだもの）。 -/
theorem f13 : (toks.drop 11826).foldl (wstepR P sbR) s_11826 = (toks.drop 12764).foldl (wstepR P sbR) s_12764 :=
  (segR (by decide) r_11826_11857).trans <| (segR (by decide) r_11857_11896).trans <| (segR (by decide) r_11896_11948).trans <| (segR (by decide) r_11948_11979).trans <| (segR (by decide) r_11979_12015).trans <| (segR (by decide) r_12015_12042).trans <| (segR (by decide) r_12042_12071).trans <| (segR (by decide) r_12071_12102).trans <| (segR (by decide) r_12102_12129).trans <| (segR (by decide) r_12129_12161).trans <| (segR (by decide) r_12161_12196).trans <| (segR (by decide) r_12196_12222).trans <| (segR (by decide) r_12222_12253).trans <| (segR (by decide) r_12253_12281).trans <| (segR (by decide) r_12281_12315).trans <| (segR (by decide) r_12315_12349).trans <| (segR (by decide) r_12349_12375).trans <| (segR (by decide) r_12375_12405).trans <| (segR (by decide) r_12405_12432).trans <| (segR (by decide) r_12432_12461).trans <| (segR (by decide) r_12461_12488).trans <| (segR (by decide) r_12488_12527).trans <| (segR (by decide) r_12527_12555).trans <| (segR (by decide) r_12555_12585).trans <| (segR (by decide) r_12585_12615).trans <| (segR (by decide) r_12615_12644).trans <| (segR (by decide) r_12644_12677).trans <| (segR (by decide) r_12677_12704).trans <| (segR (by decide) r_12704_12734).trans <| segR (by decide) r_12734_12764

end PackLean.D44.Cubindod.KC
