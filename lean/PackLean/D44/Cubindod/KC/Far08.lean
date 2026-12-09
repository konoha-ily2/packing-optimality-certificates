-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f08 of the far segments 08 (v1.0.0 KR/Far08.lean), from the parts KR/Far08_q*.lean.
import PackLean.D44.Cubindod.KR.Far08_q0
import PackLean.D44.Cubindod.KR.Far08_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 7297 から歩 8199 まで（区間 30 本をつないだもの）。 -/
theorem f08 : (toks.drop 7297).foldl (wstepR P sbR) s_7297 = (toks.drop 8199).foldl (wstepR P sbR) s_8199 :=
  (segR (by decide) r_7297_7329).trans <| (segR (by decide) r_7329_7359).trans <| (segR (by decide) r_7359_7391).trans <| (segR (by decide) r_7391_7420).trans <| (segR (by decide) r_7420_7450).trans <| (segR (by decide) r_7450_7479).trans <| (segR (by decide) r_7479_7507).trans <| (segR (by decide) r_7507_7535).trans <| (segR (by decide) r_7535_7568).trans <| (segR (by decide) r_7568_7600).trans <| (segR (by decide) r_7600_7627).trans <| (segR (by decide) r_7627_7660).trans <| (segR (by decide) r_7660_7689).trans <| (segR (by decide) r_7689_7720).trans <| (segR (by decide) r_7720_7749).trans <| (segR (by decide) r_7749_7778).trans <| (segR (by decide) r_7778_7807).trans <| (segR (by decide) r_7807_7837).trans <| (segR (by decide) r_7837_7867).trans <| (segR (by decide) r_7867_7896).trans <| (segR (by decide) r_7896_7927).trans <| (segR (by decide) r_7927_7957).trans <| (segR (by decide) r_7957_7986).trans <| (segR (by decide) r_7986_8016).trans <| (segR (by decide) r_8016_8049).trans <| (segR (by decide) r_8049_8077).trans <| (segR (by decide) r_8077_8112).trans <| (segR (by decide) r_8112_8141).trans <| (segR (by decide) r_8141_8169).trans <| segR (by decide) r_8169_8199

end PackLean.D44.Cubindod.KC
