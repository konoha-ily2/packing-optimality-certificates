-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f03 of the far segments 03 (v1.0.0 KR/Far03.lean), from the parts KR/Far03_q*.lean.
import PackLean.D44.Octinoct.KR.Far03_q0
import PackLean.D44.Octinoct.KR.Far03_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 3013 から歩 3913 まで（区間 30 本をつないだもの）。 -/
theorem f03 : (toks.drop 3013).foldl (wstepR P sbR) s_3013 = (toks.drop 3913).foldl (wstepR P sbR) s_3913 :=
  (segR (by decide) r_3013_3046).trans <| (segR (by decide) r_3046_3074).trans <| (segR (by decide) r_3074_3105).trans <| (segR (by decide) r_3105_3136).trans <| (segR (by decide) r_3136_3165).trans <| (segR (by decide) r_3165_3190).trans <| (segR (by decide) r_3190_3221).trans <| (segR (by decide) r_3221_3256).trans <| (segR (by decide) r_3256_3280).trans <| (segR (by decide) r_3280_3313).trans <| (segR (by decide) r_3313_3344).trans <| (segR (by decide) r_3344_3373).trans <| (segR (by decide) r_3373_3403).trans <| (segR (by decide) r_3403_3432).trans <| (segR (by decide) r_3432_3464).trans <| (segR (by decide) r_3464_3493).trans <| (segR (by decide) r_3493_3524).trans <| (segR (by decide) r_3524_3554).trans <| (segR (by decide) r_3554_3584).trans <| (segR (by decide) r_3584_3615).trans <| (segR (by decide) r_3615_3644).trans <| (segR (by decide) r_3644_3675).trans <| (segR (by decide) r_3675_3706).trans <| (segR (by decide) r_3706_3734).trans <| (segR (by decide) r_3734_3765).trans <| (segR (by decide) r_3765_3795).trans <| (segR (by decide) r_3795_3825).trans <| (segR (by decide) r_3825_3856).trans <| (segR (by decide) r_3856_3885).trans <| segR (by decide) r_3885_3913

end PackLean.D44.Octinoct.KC
