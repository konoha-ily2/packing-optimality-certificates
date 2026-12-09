-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f100 of the far segments 100 (v1.0.0 KR/Far100.lean), from the parts KR/Far100_q*.lean.
import PackLean.D44.Dodindod.KR.Far100_q0
import PackLean.D44.Dodindod.KR.Far100_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 93728 から歩 94630 まで（区間 30 本をつないだもの）。 -/
theorem f100 : (toks.drop 93728).foldl (wstepR P sbR) s_93728 = (toks.drop 94630).foldl (wstepR P sbR) s_94630 :=
  (segR (by decide) r_93728_93760).trans <| (segR (by decide) r_93760_93791).trans <| (segR (by decide) r_93791_93821).trans <| (segR (by decide) r_93821_93851).trans <| (segR (by decide) r_93851_93881).trans <| (segR (by decide) r_93881_93912).trans <| (segR (by decide) r_93912_93940).trans <| (segR (by decide) r_93940_93973).trans <| (segR (by decide) r_93973_94003).trans <| (segR (by decide) r_94003_94032).trans <| (segR (by decide) r_94032_94060).trans <| (segR (by decide) r_94060_94092).trans <| (segR (by decide) r_94092_94123).trans <| (segR (by decide) r_94123_94151).trans <| (segR (by decide) r_94151_94181).trans <| (segR (by decide) r_94181_94211).trans <| (segR (by decide) r_94211_94240).trans <| (segR (by decide) r_94240_94270).trans <| (segR (by decide) r_94270_94299).trans <| (segR (by decide) r_94299_94330).trans <| (segR (by decide) r_94330_94362).trans <| (segR (by decide) r_94362_94389).trans <| (segR (by decide) r_94389_94417).trans <| (segR (by decide) r_94417_94447).trans <| (segR (by decide) r_94447_94479).trans <| (segR (by decide) r_94479_94507).trans <| (segR (by decide) r_94507_94540).trans <| (segR (by decide) r_94540_94568).trans <| (segR (by decide) r_94568_94598).trans <| segR (by decide) r_94598_94630

end PackLean.D44.Dodindod.KC
