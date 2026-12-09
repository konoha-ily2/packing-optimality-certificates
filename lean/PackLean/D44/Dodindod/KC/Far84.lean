-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f84 of the far segments 84 (v1.0.0 KR/Far84.lean), from the parts KR/Far84_q*.lean.
import PackLean.D44.Dodindod.KR.Far84_q0
import PackLean.D44.Dodindod.KR.Far84_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 78438 から歩 79338 まで（区間 30 本をつないだもの）。 -/
theorem f84 : (toks.drop 78438).foldl (wstepR P sbR) s_78438 = (toks.drop 79338).foldl (wstepR P sbR) s_79338 :=
  (segR (by decide) r_78438_78466).trans <| (segR (by decide) r_78466_78496).trans <| (segR (by decide) r_78496_78527).trans <| (segR (by decide) r_78527_78556).trans <| (segR (by decide) r_78556_78584).trans <| (segR (by decide) r_78584_78618).trans <| (segR (by decide) r_78618_78645).trans <| (segR (by decide) r_78645_78673).trans <| (segR (by decide) r_78673_78708).trans <| (segR (by decide) r_78708_78736).trans <| (segR (by decide) r_78736_78769).trans <| (segR (by decide) r_78769_78795).trans <| (segR (by decide) r_78795_78823).trans <| (segR (by decide) r_78823_78855).trans <| (segR (by decide) r_78855_78888).trans <| (segR (by decide) r_78888_78920).trans <| (segR (by decide) r_78920_78949).trans <| (segR (by decide) r_78949_78978).trans <| (segR (by decide) r_78978_79007).trans <| (segR (by decide) r_79007_79037).trans <| (segR (by decide) r_79037_79067).trans <| (segR (by decide) r_79067_79097).trans <| (segR (by decide) r_79097_79127).trans <| (segR (by decide) r_79127_79157).trans <| (segR (by decide) r_79157_79188).trans <| (segR (by decide) r_79188_79217).trans <| (segR (by decide) r_79217_79250).trans <| (segR (by decide) r_79250_79275).trans <| (segR (by decide) r_79275_79308).trans <| segR (by decide) r_79308_79338

end PackLean.D44.Dodindod.KC
