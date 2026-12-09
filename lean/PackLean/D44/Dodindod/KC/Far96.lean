-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f96 of the far segments 96 (v1.0.0 KR/Far96.lean), from the parts KR/Far96_q*.lean.
import PackLean.D44.Dodindod.KR.Far96_q0
import PackLean.D44.Dodindod.KR.Far96_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 89862 から歩 90760 まで（区間 30 本をつないだもの）。 -/
theorem f96 : (toks.drop 89862).foldl (wstepR P sbR) s_89862 = (toks.drop 90760).foldl (wstepR P sbR) s_90760 :=
  (segR (by decide) r_89862_89892).trans <| (segR (by decide) r_89892_89920).trans <| (segR (by decide) r_89920_89953).trans <| (segR (by decide) r_89953_89980).trans <| (segR (by decide) r_89980_90013).trans <| (segR (by decide) r_90013_90041).trans <| (segR (by decide) r_90041_90073).trans <| (segR (by decide) r_90073_90101).trans <| (segR (by decide) r_90101_90133).trans <| (segR (by decide) r_90133_90161).trans <| (segR (by decide) r_90161_90191).trans <| (segR (by decide) r_90191_90221).trans <| (segR (by decide) r_90221_90249).trans <| (segR (by decide) r_90249_90284).trans <| (segR (by decide) r_90284_90311).trans <| (segR (by decide) r_90311_90342).trans <| (segR (by decide) r_90342_90371).trans <| (segR (by decide) r_90371_90400).trans <| (segR (by decide) r_90400_90432).trans <| (segR (by decide) r_90432_90461).trans <| (segR (by decide) r_90461_90494).trans <| (segR (by decide) r_90494_90520).trans <| (segR (by decide) r_90520_90550).trans <| (segR (by decide) r_90550_90579).trans <| (segR (by decide) r_90579_90611).trans <| (segR (by decide) r_90611_90642).trans <| (segR (by decide) r_90642_90672).trans <| (segR (by decide) r_90672_90700).trans <| (segR (by decide) r_90700_90732).trans <| segR (by decide) r_90732_90760

end PackLean.D44.Dodindod.KC
