-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f05 of the far segments 05 (v1.0.0 KR/Far05.lean), from the parts KR/Far05_q*.lean.
import PackLean.D44.Cubindod.KR.Far05_q0
import PackLean.D44.Cubindod.KR.Far05_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 4598 から歩 5498 まで（区間 30 本をつないだもの）。 -/
theorem f05 : (toks.drop 4598).foldl (wstepR P sbR) s_4598 = (toks.drop 5498).foldl (wstepR P sbR) s_5498 :=
  (segR (by decide) r_4598_4629).trans <| (segR (by decide) r_4629_4658).trans <| (segR (by decide) r_4658_4689).trans <| (segR (by decide) r_4689_4718).trans <| (segR (by decide) r_4718_4749).trans <| (segR (by decide) r_4749_4775).trans <| (segR (by decide) r_4775_4807).trans <| (segR (by decide) r_4807_4838).trans <| (segR (by decide) r_4838_4869).trans <| (segR (by decide) r_4869_4899).trans <| (segR (by decide) r_4899_4930).trans <| (segR (by decide) r_4930_4958).trans <| (segR (by decide) r_4958_4991).trans <| (segR (by decide) r_4991_5019).trans <| (segR (by decide) r_5019_5048).trans <| (segR (by decide) r_5048_5079).trans <| (segR (by decide) r_5079_5111).trans <| (segR (by decide) r_5111_5140).trans <| (segR (by decide) r_5140_5170).trans <| (segR (by decide) r_5170_5199).trans <| (segR (by decide) r_5199_5227).trans <| (segR (by decide) r_5227_5255).trans <| (segR (by decide) r_5255_5288).trans <| (segR (by decide) r_5288_5320).trans <| (segR (by decide) r_5320_5347).trans <| (segR (by decide) r_5347_5380).trans <| (segR (by decide) r_5380_5409).trans <| (segR (by decide) r_5409_5440).trans <| (segR (by decide) r_5440_5469).trans <| segR (by decide) r_5469_5498

end PackLean.D44.Cubindod.KC
