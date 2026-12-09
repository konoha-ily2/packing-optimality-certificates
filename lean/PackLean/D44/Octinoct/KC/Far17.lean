-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f17 of the far segments 17 (v1.0.0 KR/Far17.lean), from the parts KR/Far17_q*.lean.
import PackLean.D44.Octinoct.KR.Far17_q0
import PackLean.D44.Octinoct.KR.Far17_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 15750 から歩 16649 まで（区間 30 本をつないだもの）。 -/
theorem f17 : (toks.drop 15750).foldl (wstepR P sbR) s_15750 = (toks.drop 16649).foldl (wstepR P sbR) s_16649 :=
  (segR (by decide) r_15750_15779).trans <| (segR (by decide) r_15779_15812).trans <| (segR (by decide) r_15812_15840).trans <| (segR (by decide) r_15840_15867).trans <| (segR (by decide) r_15867_15898).trans <| (segR (by decide) r_15898_15927).trans <| (segR (by decide) r_15927_15957).trans <| (segR (by decide) r_15957_15989).trans <| (segR (by decide) r_15989_16019).trans <| (segR (by decide) r_16019_16048).trans <| (segR (by decide) r_16048_16080).trans <| (segR (by decide) r_16080_16108).trans <| (segR (by decide) r_16108_16136).trans <| (segR (by decide) r_16136_16168).trans <| (segR (by decide) r_16168_16196).trans <| (segR (by decide) r_16196_16226).trans <| (segR (by decide) r_16226_16258).trans <| (segR (by decide) r_16258_16286).trans <| (segR (by decide) r_16286_16322).trans <| (segR (by decide) r_16322_16350).trans <| (segR (by decide) r_16350_16377).trans <| (segR (by decide) r_16377_16408).trans <| (segR (by decide) r_16408_16439).trans <| (segR (by decide) r_16439_16469).trans <| (segR (by decide) r_16469_16497).trans <| (segR (by decide) r_16497_16533).trans <| (segR (by decide) r_16533_16558).trans <| (segR (by decide) r_16558_16584).trans <| (segR (by decide) r_16584_16620).trans <| segR (by decide) r_16620_16649

end PackLean.D44.Octinoct.KC
