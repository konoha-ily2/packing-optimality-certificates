-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f59 of the far segments 59 (v1.0.0 KR/Far59.lean), from the parts KR/Far59_q*.lean.
import PackLean.D44.Cubindod.KR.Far59_q0
import PackLean.D44.Cubindod.KR.Far59_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 53657 から歩 54561 まで（区間 30 本をつないだもの）。 -/
theorem f59 : (toks.drop 53657).foldl (wstepR P sbR) s_53657 = (toks.drop 54561).foldl (wstepR P sbR) s_54561 :=
  (segR (by decide) r_53657_53690).trans <| (segR (by decide) r_53690_53717).trans <| (segR (by decide) r_53717_53747).trans <| (segR (by decide) r_53747_53779).trans <| (segR (by decide) r_53779_53810).trans <| (segR (by decide) r_53810_53838).trans <| (segR (by decide) r_53838_53871).trans <| (segR (by decide) r_53871_53897).trans <| (segR (by decide) r_53897_53925).trans <| (segR (by decide) r_53925_53959).trans <| (segR (by decide) r_53959_53991).trans <| (segR (by decide) r_53991_54019).trans <| (segR (by decide) r_54019_54048).trans <| (segR (by decide) r_54048_54080).trans <| (segR (by decide) r_54080_54111).trans <| (segR (by decide) r_54111_54141).trans <| (segR (by decide) r_54141_54170).trans <| (segR (by decide) r_54170_54200).trans <| (segR (by decide) r_54200_54231).trans <| (segR (by decide) r_54231_54259).trans <| (segR (by decide) r_54259_54288).trans <| (segR (by decide) r_54288_54319).trans <| (segR (by decide) r_54319_54348).trans <| (segR (by decide) r_54348_54377).trans <| (segR (by decide) r_54377_54410).trans <| (segR (by decide) r_54410_54439).trans <| (segR (by decide) r_54439_54468).trans <| (segR (by decide) r_54468_54500).trans <| (segR (by decide) r_54500_54529).trans <| segR (by decide) r_54529_54561

end PackLean.D44.Cubindod.KC
