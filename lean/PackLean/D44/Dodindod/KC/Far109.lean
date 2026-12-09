-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f109 of the far segments 109 (v1.0.0 KR/Far109.lean), from the parts KR/Far109_q*.lean.
import PackLean.D44.Dodindod.KR.Far109_q0
import PackLean.D44.Dodindod.KR.Far109_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 101834 から歩 102733 まで（区間 30 本をつないだもの）。 -/
theorem f109 : (toks.drop 101834).foldl (wstepR P sbR) s_101834 = (toks.drop 102733).foldl (wstepR P sbR) s_102733 :=
  (segR (by decide) r_101834_101863).trans <| (segR (by decide) r_101863_101898).trans <| (segR (by decide) r_101898_101929).trans <| (segR (by decide) r_101929_101956).trans <| (segR (by decide) r_101956_101987).trans <| (segR (by decide) r_101987_102015).trans <| (segR (by decide) r_102015_102045).trans <| (segR (by decide) r_102045_102075).trans <| (segR (by decide) r_102075_102105).trans <| (segR (by decide) r_102105_102135).trans <| (segR (by decide) r_102135_102161).trans <| (segR (by decide) r_102161_102195).trans <| (segR (by decide) r_102195_102225).trans <| (segR (by decide) r_102225_102254).trans <| (segR (by decide) r_102254_102282).trans <| (segR (by decide) r_102282_102313).trans <| (segR (by decide) r_102313_102341).trans <| (segR (by decide) r_102341_102373).trans <| (segR (by decide) r_102373_102403).trans <| (segR (by decide) r_102403_102430).trans <| (segR (by decide) r_102430_102470).trans <| (segR (by decide) r_102470_102500).trans <| (segR (by decide) r_102500_102529).trans <| (segR (by decide) r_102529_102559).trans <| (segR (by decide) r_102559_102584).trans <| (segR (by decide) r_102584_102616).trans <| (segR (by decide) r_102616_102645).trans <| (segR (by decide) r_102645_102676).trans <| (segR (by decide) r_102676_102703).trans <| segR (by decide) r_102703_102733

end PackLean.D44.Dodindod.KC
