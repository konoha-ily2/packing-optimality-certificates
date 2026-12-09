-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f59 of the far segments 59 (v1.0.0 KR/Far59.lean), from the parts KR/Far59_q*.lean.
import PackLean.D44.Icoinico.KR.Far59_q0
import PackLean.D44.Icoinico.KR.Far59_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 53981 から歩 54923 まで（区間 30 本をつないだもの）。 -/
theorem f59 : (toks.drop 53981).foldl (wstepR P sbR) s_53981 = (toks.drop 54923).foldl (wstepR P sbR) s_54923 :=
  (segR (by decide) r_53981_54020).trans <| (segR (by decide) r_54020_54057).trans <| (segR (by decide) r_54057_54109).trans <| (segR (by decide) r_54109_54141).trans <| (segR (by decide) r_54141_54172).trans <| (segR (by decide) r_54172_54202).trans <| (segR (by decide) r_54202_54232).trans <| (segR (by decide) r_54232_54261).trans <| (segR (by decide) r_54261_54290).trans <| (segR (by decide) r_54290_54319).trans <| (segR (by decide) r_54319_54349).trans <| (segR (by decide) r_54349_54377).trans <| (segR (by decide) r_54377_54409).trans <| (segR (by decide) r_54409_54440).trans <| (segR (by decide) r_54440_54470).trans <| (segR (by decide) r_54470_54503).trans <| (segR (by decide) r_54503_54532).trans <| (segR (by decide) r_54532_54559).trans <| (segR (by decide) r_54559_54591).trans <| (segR (by decide) r_54591_54621).trans <| (segR (by decide) r_54621_54650).trans <| (segR (by decide) r_54650_54683).trans <| (segR (by decide) r_54683_54710).trans <| (segR (by decide) r_54710_54739).trans <| (segR (by decide) r_54739_54771).trans <| (segR (by decide) r_54771_54801).trans <| (segR (by decide) r_54801_54830).trans <| (segR (by decide) r_54830_54858).trans <| (segR (by decide) r_54858_54891).trans <| segR (by decide) r_54891_54923

end PackLean.D44.Icoinico.KC
