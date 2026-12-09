-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f50 of the far segments 50 (v1.0.0 KR/Far50.lean), from the parts KR/Far50_q*.lean.
import PackLean.D44.Icoinico.KR.Far50_q0
import PackLean.D44.Icoinico.KR.Far50_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 45556 から歩 46456 まで（区間 30 本をつないだもの）。 -/
theorem f50 : (toks.drop 45556).foldl (wstepR P sbR) s_45556 = (toks.drop 46456).foldl (wstepR P sbR) s_46456 :=
  (segR (by decide) r_45556_45585).trans <| (segR (by decide) r_45585_45616).trans <| (segR (by decide) r_45616_45647).trans <| (segR (by decide) r_45647_45675).trans <| (segR (by decide) r_45675_45704).trans <| (segR (by decide) r_45704_45734).trans <| (segR (by decide) r_45734_45766).trans <| (segR (by decide) r_45766_45796).trans <| (segR (by decide) r_45796_45824).trans <| (segR (by decide) r_45824_45856).trans <| (segR (by decide) r_45856_45886).trans <| (segR (by decide) r_45886_45914).trans <| (segR (by decide) r_45914_45944).trans <| (segR (by decide) r_45944_45975).trans <| (segR (by decide) r_45975_46004).trans <| (segR (by decide) r_46004_46035).trans <| (segR (by decide) r_46035_46065).trans <| (segR (by decide) r_46065_46095).trans <| (segR (by decide) r_46095_46123).trans <| (segR (by decide) r_46123_46153).trans <| (segR (by decide) r_46153_46184).trans <| (segR (by decide) r_46184_46212).trans <| (segR (by decide) r_46212_46244).trans <| (segR (by decide) r_46244_46271).trans <| (segR (by decide) r_46271_46305).trans <| (segR (by decide) r_46305_46336).trans <| (segR (by decide) r_46336_46365).trans <| (segR (by decide) r_46365_46396).trans <| (segR (by decide) r_46396_46425).trans <| segR (by decide) r_46425_46456

end PackLean.D44.Icoinico.KC
