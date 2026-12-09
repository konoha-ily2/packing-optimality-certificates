-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f33 of the far segments 33 (v1.0.0 KR/Far33.lean), from the parts KR/Far33_q*.lean.
import PackLean.D44.Dodindod.KR.Far33_q0
import PackLean.D44.Dodindod.KR.Far33_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 31025 から歩 32102 まで（区間 30 本をつないだもの）。 -/
theorem f33 : (toks.drop 31025).foldl (wstepR P sbR) s_31025 = (toks.drop 32102).foldl (wstepR P sbR) s_32102 :=
  (segR (by decide) r_31025_31053).trans <| (segR (by decide) r_31053_31093).trans <| (segR (by decide) r_31093_31128).trans <| (segR (by decide) r_31128_31166).trans <| (segR (by decide) r_31166_31198).trans <| (segR (by decide) r_31198_31244).trans <| (segR (by decide) r_31244_31277).trans <| (segR (by decide) r_31277_31309).trans <| (segR (by decide) r_31309_31360).trans <| (segR (by decide) r_31360_31395).trans <| (segR (by decide) r_31395_31433).trans <| (segR (by decide) r_31433_31474).trans <| (segR (by decide) r_31474_31512).trans <| (segR (by decide) r_31512_31551).trans <| (segR (by decide) r_31551_31600).trans <| (segR (by decide) r_31600_31638).trans <| (segR (by decide) r_31638_31681).trans <| (segR (by decide) r_31681_31717).trans <| (segR (by decide) r_31717_31762).trans <| (segR (by decide) r_31762_31796).trans <| (segR (by decide) r_31796_31830).trans <| (segR (by decide) r_31830_31861).trans <| (segR (by decide) r_31861_31890).trans <| (segR (by decide) r_31890_31920).trans <| (segR (by decide) r_31920_31949).trans <| (segR (by decide) r_31949_31979).trans <| (segR (by decide) r_31979_32008).trans <| (segR (by decide) r_32008_32042).trans <| (segR (by decide) r_32042_32070).trans <| segR (by decide) r_32070_32102

end PackLean.D44.Dodindod.KC
