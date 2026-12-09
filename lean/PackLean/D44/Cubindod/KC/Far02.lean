-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f02 of the far segments 02 (v1.0.0 KR/Far02.lean), from the parts KR/Far02_q*.lean.
import PackLean.D44.Cubindod.KR.Far02_q0
import PackLean.D44.Cubindod.KR.Far02_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 1898 から歩 2798 まで（区間 30 本をつないだもの）。 -/
theorem f02 : (toks.drop 1898).foldl (wstepR P sbR) s_1898 = (toks.drop 2798).foldl (wstepR P sbR) s_2798 :=
  (segR (by decide) r_1898_1927).trans <| (segR (by decide) r_1927_1957).trans <| (segR (by decide) r_1957_1989).trans <| (segR (by decide) r_1989_2021).trans <| (segR (by decide) r_2021_2047).trans <| (segR (by decide) r_2047_2081).trans <| (segR (by decide) r_2081_2110).trans <| (segR (by decide) r_2110_2139).trans <| (segR (by decide) r_2139_2170).trans <| (segR (by decide) r_2170_2199).trans <| (segR (by decide) r_2199_2230).trans <| (segR (by decide) r_2230_2258).trans <| (segR (by decide) r_2258_2288).trans <| (segR (by decide) r_2288_2318).trans <| (segR (by decide) r_2318_2346).trans <| (segR (by decide) r_2346_2378).trans <| (segR (by decide) r_2378_2407).trans <| (segR (by decide) r_2407_2437).trans <| (segR (by decide) r_2437_2467).trans <| (segR (by decide) r_2467_2498).trans <| (segR (by decide) r_2498_2529).trans <| (segR (by decide) r_2529_2558).trans <| (segR (by decide) r_2558_2590).trans <| (segR (by decide) r_2590_2618).trans <| (segR (by decide) r_2618_2647).trans <| (segR (by decide) r_2647_2678).trans <| (segR (by decide) r_2678_2708).trans <| (segR (by decide) r_2708_2737).trans <| (segR (by decide) r_2737_2768).trans <| segR (by decide) r_2768_2798

end PackLean.D44.Cubindod.KC
