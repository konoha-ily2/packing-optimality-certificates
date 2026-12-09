-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f13 of the far segments 13 (v1.0.0 KR/Far13.lean), from the parts KR/Far13_q*.lean.
import PackLean.D44.Dodindod.KR.Far13_q0
import PackLean.D44.Dodindod.KR.Far13_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 12201 から歩 13225 まで（区間 30 本をつないだもの）。 -/
theorem f13 : (toks.drop 12201).foldl (wstepR P sbR) s_12201 = (toks.drop 13225).foldl (wstepR P sbR) s_13225 :=
  (segR (by decide) r_12201_12240).trans <| (segR (by decide) r_12240_12270).trans <| (segR (by decide) r_12270_12303).trans <| (segR (by decide) r_12303_12344).trans <| (segR (by decide) r_12344_12373).trans <| (segR (by decide) r_12373_12402).trans <| (segR (by decide) r_12402_12430).trans <| (segR (by decide) r_12430_12467).trans <| (segR (by decide) r_12467_12501).trans <| (segR (by decide) r_12501_12533).trans <| (segR (by decide) r_12533_12574).trans <| (segR (by decide) r_12574_12601).trans <| (segR (by decide) r_12601_12632).trans <| (segR (by decide) r_12632_12659).trans <| (segR (by decide) r_12659_12697).trans <| (segR (by decide) r_12697_12728).trans <| (segR (by decide) r_12728_12760).trans <| (segR (by decide) r_12760_12797).trans <| (segR (by decide) r_12797_12830).trans <| (segR (by decide) r_12830_12869).trans <| (segR (by decide) r_12869_12906).trans <| (segR (by decide) r_12906_12935).trans <| (segR (by decide) r_12935_12971).trans <| (segR (by decide) r_12971_13007).trans <| (segR (by decide) r_13007_13038).trans <| (segR (by decide) r_13038_13073).trans <| (segR (by decide) r_13073_13102).trans <| (segR (by decide) r_13102_13140).trans <| (segR (by decide) r_13140_13185).trans <| segR (by decide) r_13185_13225

end PackLean.D44.Dodindod.KC
