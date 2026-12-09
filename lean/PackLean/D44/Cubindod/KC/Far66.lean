-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f66 of the far segments 66 (v1.0.0 KR/Far66.lean), from the parts KR/Far66_q*.lean.
import PackLean.D44.Cubindod.KR.Far66_q0
import PackLean.D44.Cubindod.KR.Far66_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 59974 から歩 60871 まで（区間 30 本をつないだもの）。 -/
theorem f66 : (toks.drop 59974).foldl (wstepR P sbR) s_59974 = (toks.drop 60871).foldl (wstepR P sbR) s_60871 :=
  (segR (by decide) r_59974_60007).trans <| (segR (by decide) r_60007_60037).trans <| (segR (by decide) r_60037_60066).trans <| (segR (by decide) r_60066_60096).trans <| (segR (by decide) r_60096_60128).trans <| (segR (by decide) r_60128_60158).trans <| (segR (by decide) r_60158_60189).trans <| (segR (by decide) r_60189_60218).trans <| (segR (by decide) r_60218_60250).trans <| (segR (by decide) r_60250_60277).trans <| (segR (by decide) r_60277_60307).trans <| (segR (by decide) r_60307_60337).trans <| (segR (by decide) r_60337_60365).trans <| (segR (by decide) r_60365_60397).trans <| (segR (by decide) r_60397_60425).trans <| (segR (by decide) r_60425_60457).trans <| (segR (by decide) r_60457_60489).trans <| (segR (by decide) r_60489_60516).trans <| (segR (by decide) r_60516_60546).trans <| (segR (by decide) r_60546_60573).trans <| (segR (by decide) r_60573_60605).trans <| (segR (by decide) r_60605_60632).trans <| (segR (by decide) r_60632_60665).trans <| (segR (by decide) r_60665_60696).trans <| (segR (by decide) r_60696_60723).trans <| (segR (by decide) r_60723_60756).trans <| (segR (by decide) r_60756_60785).trans <| (segR (by decide) r_60785_60816).trans <| (segR (by decide) r_60816_60846).trans <| segR (by decide) r_60846_60871

end PackLean.D44.Cubindod.KC
