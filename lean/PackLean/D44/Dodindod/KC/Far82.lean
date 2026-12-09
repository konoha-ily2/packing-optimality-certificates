-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f82 of the far segments 82 (v1.0.0 KR/Far82.lean), from the parts KR/Far82_q*.lean.
import PackLean.D44.Dodindod.KR.Far82_q0
import PackLean.D44.Dodindod.KR.Far82_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 76639 から歩 77537 まで（区間 30 本をつないだもの）。 -/
theorem f82 : (toks.drop 76639).foldl (wstepR P sbR) s_76639 = (toks.drop 77537).foldl (wstepR P sbR) s_77537 :=
  (segR (by decide) r_76639_76668).trans <| (segR (by decide) r_76668_76698).trans <| (segR (by decide) r_76698_76726).trans <| (segR (by decide) r_76726_76759).trans <| (segR (by decide) r_76759_76787).trans <| (segR (by decide) r_76787_76816).trans <| (segR (by decide) r_76816_76848).trans <| (segR (by decide) r_76848_76879).trans <| (segR (by decide) r_76879_76907).trans <| (segR (by decide) r_76907_76939).trans <| (segR (by decide) r_76939_76966).trans <| (segR (by decide) r_76966_76997).trans <| (segR (by decide) r_76997_77025).trans <| (segR (by decide) r_77025_77058).trans <| (segR (by decide) r_77058_77087).trans <| (segR (by decide) r_77087_77117).trans <| (segR (by decide) r_77117_77144).trans <| (segR (by decide) r_77144_77177).trans <| (segR (by decide) r_77177_77206).trans <| (segR (by decide) r_77206_77236).trans <| (segR (by decide) r_77236_77265).trans <| (segR (by decide) r_77265_77297).trans <| (segR (by decide) r_77297_77328).trans <| (segR (by decide) r_77328_77355).trans <| (segR (by decide) r_77355_77387).trans <| (segR (by decide) r_77387_77417).trans <| (segR (by decide) r_77417_77447).trans <| (segR (by decide) r_77447_77475).trans <| (segR (by decide) r_77475_77506).trans <| segR (by decide) r_77506_77537

end PackLean.D44.Dodindod.KC
