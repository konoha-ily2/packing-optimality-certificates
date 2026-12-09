-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f67 of the far segments 67 (v1.0.0 KR/Far67.lean), from the parts KR/Far67_q*.lean.
import PackLean.D44.Dodindod.KR.Far67_q0
import PackLean.D44.Dodindod.KR.Far67_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 63032 から歩 63930 まで（区間 30 本をつないだもの）。 -/
theorem f67 : (toks.drop 63032).foldl (wstepR P sbR) s_63032 = (toks.drop 63930).foldl (wstepR P sbR) s_63930 :=
  (segR (by decide) r_63032_63062).trans <| (segR (by decide) r_63062_63093).trans <| (segR (by decide) r_63093_63120).trans <| (segR (by decide) r_63120_63151).trans <| (segR (by decide) r_63151_63180).trans <| (segR (by decide) r_63180_63212).trans <| (segR (by decide) r_63212_63243).trans <| (segR (by decide) r_63243_63271).trans <| (segR (by decide) r_63271_63302).trans <| (segR (by decide) r_63302_63330).trans <| (segR (by decide) r_63330_63359).trans <| (segR (by decide) r_63359_63392).trans <| (segR (by decide) r_63392_63421).trans <| (segR (by decide) r_63421_63452).trans <| (segR (by decide) r_63452_63483).trans <| (segR (by decide) r_63483_63511).trans <| (segR (by decide) r_63511_63543).trans <| (segR (by decide) r_63543_63572).trans <| (segR (by decide) r_63572_63601).trans <| (segR (by decide) r_63601_63633).trans <| (segR (by decide) r_63633_63659).trans <| (segR (by decide) r_63659_63690).trans <| (segR (by decide) r_63690_63723).trans <| (segR (by decide) r_63723_63753).trans <| (segR (by decide) r_63753_63781).trans <| (segR (by decide) r_63781_63810).trans <| (segR (by decide) r_63810_63840).trans <| (segR (by decide) r_63840_63873).trans <| (segR (by decide) r_63873_63900).trans <| segR (by decide) r_63900_63930

end PackLean.D44.Dodindod.KC
