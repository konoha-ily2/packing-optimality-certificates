-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f00 of the far segments 00 (v1.0.0 KR/Far00.lean), from the parts KR/Far00_q*.lean.
import PackLean.D44.Cubindod.KR.Far00_q0
import PackLean.D44.Cubindod.KR.Far00_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 0 から歩 998 まで（区間 30 本をつないだもの）。 -/
theorem f00 : (toks.drop 0).foldl (wstepR P sbR) s_0 = (toks.drop 998).foldl (wstepR P sbR) s_998 :=
  (segR (by decide) r_0_74).trans <| (segR (by decide) r_74_115).trans <| (segR (by decide) r_115_161).trans <| (segR (by decide) r_161_197).trans <| (segR (by decide) r_197_228).trans <| (segR (by decide) r_228_262).trans <| (segR (by decide) r_262_305).trans <| (segR (by decide) r_305_334).trans <| (segR (by decide) r_334_364).trans <| (segR (by decide) r_364_395).trans <| (segR (by decide) r_395_424).trans <| (segR (by decide) r_424_454).trans <| (segR (by decide) r_454_484).trans <| (segR (by decide) r_484_514).trans <| (segR (by decide) r_514_545).trans <| (segR (by decide) r_545_580).trans <| (segR (by decide) r_580_610).trans <| (segR (by decide) r_610_635).trans <| (segR (by decide) r_635_669).trans <| (segR (by decide) r_669_696).trans <| (segR (by decide) r_696_725).trans <| (segR (by decide) r_725_756).trans <| (segR (by decide) r_756_784).trans <| (segR (by decide) r_784_817).trans <| (segR (by decide) r_817_846).trans <| (segR (by decide) r_846_877).trans <| (segR (by decide) r_877_907).trans <| (segR (by decide) r_907_934).trans <| (segR (by decide) r_934_965).trans <| segR (by decide) r_965_998

end PackLean.D44.Cubindod.KC
