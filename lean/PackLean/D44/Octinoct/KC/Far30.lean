-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f30 of the far segments 30 (v1.0.0 KR/Far30.lean), from the parts KR/Far30_q*.lean.
import PackLean.D44.Octinoct.KR.Far30_q0
import PackLean.D44.Octinoct.KR.Far30_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 27779 から歩 28681 まで（区間 30 本をつないだもの）。 -/
theorem f30 : (toks.drop 27779).foldl (wstepR P sbR) s_27779 = (toks.drop 28681).foldl (wstepR P sbR) s_28681 :=
  (segR (by decide) r_27779_27807).trans <| (segR (by decide) r_27807_27838).trans <| (segR (by decide) r_27838_27868).trans <| (segR (by decide) r_27868_27899).trans <| (segR (by decide) r_27899_27929).trans <| (segR (by decide) r_27929_27955).trans <| (segR (by decide) r_27955_27986).trans <| (segR (by decide) r_27986_28020).trans <| (segR (by decide) r_28020_28050).trans <| (segR (by decide) r_28050_28078).trans <| (segR (by decide) r_28078_28110).trans <| (segR (by decide) r_28110_28138).trans <| (segR (by decide) r_28138_28169).trans <| (segR (by decide) r_28169_28200).trans <| (segR (by decide) r_28200_28230).trans <| (segR (by decide) r_28230_28259).trans <| (segR (by decide) r_28259_28290).trans <| (segR (by decide) r_28290_28319).trans <| (segR (by decide) r_28319_28348).trans <| (segR (by decide) r_28348_28378).trans <| (segR (by decide) r_28378_28407).trans <| (segR (by decide) r_28407_28441).trans <| (segR (by decide) r_28441_28470).trans <| (segR (by decide) r_28470_28503).trans <| (segR (by decide) r_28503_28530).trans <| (segR (by decide) r_28530_28561).trans <| (segR (by decide) r_28561_28590).trans <| (segR (by decide) r_28590_28621).trans <| (segR (by decide) r_28621_28652).trans <| segR (by decide) r_28652_28681

end PackLean.D44.Octinoct.KC
