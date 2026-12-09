-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f76 of the far segments 76 (v1.0.0 KR/Far76.lean), from the parts KR/Far76_q*.lean.
import PackLean.D44.Cubindod.KR.Far76_q0
import PackLean.D44.Cubindod.KR.Far76_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 68960 から歩 69858 まで（区間 30 本をつないだもの）。 -/
theorem f76 : (toks.drop 68960).foldl (wstepR P sbR) s_68960 = (toks.drop 69858).foldl (wstepR P sbR) s_69858 :=
  (segR (by decide) r_68960_68989).trans <| (segR (by decide) r_68989_69018).trans <| (segR (by decide) r_69018_69054).trans <| (segR (by decide) r_69054_69079).trans <| (segR (by decide) r_69079_69108).trans <| (segR (by decide) r_69108_69137).trans <| (segR (by decide) r_69137_69165).trans <| (segR (by decide) r_69165_69197).trans <| (segR (by decide) r_69197_69230).trans <| (segR (by decide) r_69230_69260).trans <| (segR (by decide) r_69260_69288).trans <| (segR (by decide) r_69288_69317).trans <| (segR (by decide) r_69317_69351).trans <| (segR (by decide) r_69351_69380).trans <| (segR (by decide) r_69380_69410).trans <| (segR (by decide) r_69410_69441).trans <| (segR (by decide) r_69441_69469).trans <| (segR (by decide) r_69469_69500).trans <| (segR (by decide) r_69500_69531).trans <| (segR (by decide) r_69531_69562).trans <| (segR (by decide) r_69562_69588).trans <| (segR (by decide) r_69588_69618).trans <| (segR (by decide) r_69618_69653).trans <| (segR (by decide) r_69653_69681).trans <| (segR (by decide) r_69681_69706).trans <| (segR (by decide) r_69706_69740).trans <| (segR (by decide) r_69740_69769).trans <| (segR (by decide) r_69769_69797).trans <| (segR (by decide) r_69797_69826).trans <| segR (by decide) r_69826_69858

end PackLean.D44.Cubindod.KC
