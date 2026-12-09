-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f69 of the far segments 69 (v1.0.0 KR/Far69.lean), from the parts KR/Far69_q*.lean.
import PackLean.D44.Dodindod.KR.Far69_q0
import PackLean.D44.Dodindod.KR.Far69_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 64830 から歩 65733 まで（区間 30 本をつないだもの）。 -/
theorem f69 : (toks.drop 64830).foldl (wstepR P sbR) s_64830 = (toks.drop 65733).foldl (wstepR P sbR) s_65733 :=
  (segR (by decide) r_64830_64857).trans <| (segR (by decide) r_64857_64891).trans <| (segR (by decide) r_64891_64922).trans <| (segR (by decide) r_64922_64950).trans <| (segR (by decide) r_64950_64981).trans <| (segR (by decide) r_64981_65011).trans <| (segR (by decide) r_65011_65039).trans <| (segR (by decide) r_65039_65071).trans <| (segR (by decide) r_65071_65102).trans <| (segR (by decide) r_65102_65130).trans <| (segR (by decide) r_65130_65160).trans <| (segR (by decide) r_65160_65190).trans <| (segR (by decide) r_65190_65222).trans <| (segR (by decide) r_65222_65252).trans <| (segR (by decide) r_65252_65280).trans <| (segR (by decide) r_65280_65312).trans <| (segR (by decide) r_65312_65341).trans <| (segR (by decide) r_65341_65371).trans <| (segR (by decide) r_65371_65399).trans <| (segR (by decide) r_65399_65432).trans <| (segR (by decide) r_65432_65459).trans <| (segR (by decide) r_65459_65491).trans <| (segR (by decide) r_65491_65517).trans <| (segR (by decide) r_65517_65551).trans <| (segR (by decide) r_65551_65581).trans <| (segR (by decide) r_65581_65611).trans <| (segR (by decide) r_65611_65642).trans <| (segR (by decide) r_65642_65672).trans <| (segR (by decide) r_65672_65702).trans <| segR (by decide) r_65702_65733

end PackLean.D44.Dodindod.KC
