-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f83 of the far segments 83 (v1.0.0 KR/Far83.lean), from the parts KR/Far83_q*.lean.
import PackLean.D44.Dodindod.KR.Far83_q0
import PackLean.D44.Dodindod.KR.Far83_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 77537 から歩 78438 まで（区間 30 本をつないだもの）。 -/
theorem f83 : (toks.drop 77537).foldl (wstepR P sbR) s_77537 = (toks.drop 78438).foldl (wstepR P sbR) s_78438 :=
  (segR (by decide) r_77537_77568).trans <| (segR (by decide) r_77568_77596).trans <| (segR (by decide) r_77596_77628).trans <| (segR (by decide) r_77628_77657).trans <| (segR (by decide) r_77657_77687).trans <| (segR (by decide) r_77687_77716).trans <| (segR (by decide) r_77716_77747).trans <| (segR (by decide) r_77747_77774).trans <| (segR (by decide) r_77774_77806).trans <| (segR (by decide) r_77806_77836).trans <| (segR (by decide) r_77836_77864).trans <| (segR (by decide) r_77864_77897).trans <| (segR (by decide) r_77897_77926).trans <| (segR (by decide) r_77926_77955).trans <| (segR (by decide) r_77955_77986).trans <| (segR (by decide) r_77986_78016).trans <| (segR (by decide) r_78016_78046).trans <| (segR (by decide) r_78046_78077).trans <| (segR (by decide) r_78077_78105).trans <| (segR (by decide) r_78105_78134).trans <| (segR (by decide) r_78134_78166).trans <| (segR (by decide) r_78166_78197).trans <| (segR (by decide) r_78197_78226).trans <| (segR (by decide) r_78226_78258).trans <| (segR (by decide) r_78258_78287).trans <| (segR (by decide) r_78287_78318).trans <| (segR (by decide) r_78318_78347).trans <| (segR (by decide) r_78347_78376).trans <| (segR (by decide) r_78376_78407).trans <| segR (by decide) r_78407_78438

end PackLean.D44.Dodindod.KC
