-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f44 of the far segments 44 (v1.0.0 KR/Far44.lean), from the parts KR/Far44_q*.lean.
import PackLean.D44.Icoinico.KR.Far44_q0
import PackLean.D44.Icoinico.KR.Far44_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 40090 から歩 41034 まで（区間 30 本をつないだもの）。 -/
theorem f44 : (toks.drop 40090).foldl (wstepR P sbR) s_40090 = (toks.drop 41034).foldl (wstepR P sbR) s_41034 :=
  (segR (by decide) r_40090_40129).trans <| (segR (by decide) r_40129_40163).trans <| (segR (by decide) r_40163_40197).trans <| (segR (by decide) r_40197_40227).trans <| (segR (by decide) r_40227_40256).trans <| (segR (by decide) r_40256_40284).trans <| (segR (by decide) r_40284_40318).trans <| (segR (by decide) r_40318_40347).trans <| (segR (by decide) r_40347_40380).trans <| (segR (by decide) r_40380_40410).trans <| (segR (by decide) r_40410_40440).trans <| (segR (by decide) r_40440_40469).trans <| (segR (by decide) r_40469_40498).trans <| (segR (by decide) r_40498_40531).trans <| (segR (by decide) r_40531_40562).trans <| (segR (by decide) r_40562_40600).trans <| (segR (by decide) r_40600_40638).trans <| (segR (by decide) r_40638_40673).trans <| (segR (by decide) r_40673_40702).trans <| (segR (by decide) r_40702_40735).trans <| (segR (by decide) r_40735_40765).trans <| (segR (by decide) r_40765_40794).trans <| (segR (by decide) r_40794_40826).trans <| (segR (by decide) r_40826_40857).trans <| (segR (by decide) r_40857_40886).trans <| (segR (by decide) r_40886_40914).trans <| (segR (by decide) r_40914_40944).trans <| (segR (by decide) r_40944_40974).trans <| (segR (by decide) r_40974_41006).trans <| segR (by decide) r_41006_41034

end PackLean.D44.Icoinico.KC
