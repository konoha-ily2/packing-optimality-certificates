-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f68 of the far segments 68 (v1.0.0 KR/Far68.lean), from the parts KR/Far68_q*.lean.
import PackLean.D44.Dodindod.KR.Far68_q0
import PackLean.D44.Dodindod.KR.Far68_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 63930 から歩 64830 まで（区間 30 本をつないだもの）。 -/
theorem f68 : (toks.drop 63930).foldl (wstepR P sbR) s_63930 = (toks.drop 64830).foldl (wstepR P sbR) s_64830 :=
  (segR (by decide) r_63930_63962).trans <| (segR (by decide) r_63962_63989).trans <| (segR (by decide) r_63989_64021).trans <| (segR (by decide) r_64021_64050).trans <| (segR (by decide) r_64050_64076).trans <| (segR (by decide) r_64076_64111).trans <| (segR (by decide) r_64111_64140).trans <| (segR (by decide) r_64140_64168).trans <| (segR (by decide) r_64168_64200).trans <| (segR (by decide) r_64200_64230).trans <| (segR (by decide) r_64230_64259).trans <| (segR (by decide) r_64259_64291).trans <| (segR (by decide) r_64291_64320).trans <| (segR (by decide) r_64320_64349).trans <| (segR (by decide) r_64349_64380).trans <| (segR (by decide) r_64380_64410).trans <| (segR (by decide) r_64410_64443).trans <| (segR (by decide) r_64443_64469).trans <| (segR (by decide) r_64469_64501).trans <| (segR (by decide) r_64501_64531).trans <| (segR (by decide) r_64531_64561).trans <| (segR (by decide) r_64561_64591).trans <| (segR (by decide) r_64591_64620).trans <| (segR (by decide) r_64620_64651).trans <| (segR (by decide) r_64651_64679).trans <| (segR (by decide) r_64679_64712).trans <| (segR (by decide) r_64712_64741).trans <| (segR (by decide) r_64741_64770).trans <| (segR (by decide) r_64770_64797).trans <| segR (by decide) r_64797_64830

end PackLean.D44.Dodindod.KC
