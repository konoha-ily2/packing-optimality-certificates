-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f05 of the far segments 05 (v1.0.0 KR/Far05.lean), from the parts KR/Far05_q*.lean.
import PackLean.D44.Dodindod.KR.Far05_q0
import PackLean.D44.Dodindod.KR.Far05_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 4995 から歩 5902 まで（区間 30 本をつないだもの）。 -/
theorem f05 : (toks.drop 4995).foldl (wstepR P sbR) s_4995 = (toks.drop 5902).foldl (wstepR P sbR) s_5902 :=
  (segR (by decide) r_4995_5024).trans <| (segR (by decide) r_5024_5054).trans <| (segR (by decide) r_5054_5086).trans <| (segR (by decide) r_5086_5125).trans <| (segR (by decide) r_5125_5155).trans <| (segR (by decide) r_5155_5184).trans <| (segR (by decide) r_5184_5213).trans <| (segR (by decide) r_5213_5245).trans <| (segR (by decide) r_5245_5275).trans <| (segR (by decide) r_5275_5306).trans <| (segR (by decide) r_5306_5334).trans <| (segR (by decide) r_5334_5363).trans <| (segR (by decide) r_5363_5392).trans <| (segR (by decide) r_5392_5426).trans <| (segR (by decide) r_5426_5454).trans <| (segR (by decide) r_5454_5485).trans <| (segR (by decide) r_5485_5515).trans <| (segR (by decide) r_5515_5544).trans <| (segR (by decide) r_5544_5576).trans <| (segR (by decide) r_5576_5605).trans <| (segR (by decide) r_5605_5633).trans <| (segR (by decide) r_5633_5666).trans <| (segR (by decide) r_5666_5695).trans <| (segR (by decide) r_5695_5724).trans <| (segR (by decide) r_5724_5753).trans <| (segR (by decide) r_5753_5785).trans <| (segR (by decide) r_5785_5815).trans <| (segR (by decide) r_5815_5846).trans <| (segR (by decide) r_5846_5874).trans <| segR (by decide) r_5874_5902

end PackLean.D44.Dodindod.KC
