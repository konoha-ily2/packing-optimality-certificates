-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f35 of the far segments 35 (v1.0.0 KR/Far35.lean), from the parts KR/Far35_q*.lean.
import PackLean.D44.Cubindod.KR.Far35_q0
import PackLean.D44.Cubindod.KR.Far35_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 31779 から歩 32681 まで（区間 30 本をつないだもの）。 -/
theorem f35 : (toks.drop 31779).foldl (wstepR P sbR) s_31779 = (toks.drop 32681).foldl (wstepR P sbR) s_32681 :=
  (segR (by decide) r_31779_31806).trans <| (segR (by decide) r_31806_31838).trans <| (segR (by decide) r_31838_31866).trans <| (segR (by decide) r_31866_31898).trans <| (segR (by decide) r_31898_31927).trans <| (segR (by decide) r_31927_31960).trans <| (segR (by decide) r_31960_31988).trans <| (segR (by decide) r_31988_32022).trans <| (segR (by decide) r_32022_32050).trans <| (segR (by decide) r_32050_32079).trans <| (segR (by decide) r_32079_32106).trans <| (segR (by decide) r_32106_32136).trans <| (segR (by decide) r_32136_32173).trans <| (segR (by decide) r_32173_32199).trans <| (segR (by decide) r_32199_32230).trans <| (segR (by decide) r_32230_32257).trans <| (segR (by decide) r_32257_32289).trans <| (segR (by decide) r_32289_32317).trans <| (segR (by decide) r_32317_32349).trans <| (segR (by decide) r_32349_32378).trans <| (segR (by decide) r_32378_32411).trans <| (segR (by decide) r_32411_32439).trans <| (segR (by decide) r_32439_32473).trans <| (segR (by decide) r_32473_32501).trans <| (segR (by decide) r_32501_32530).trans <| (segR (by decide) r_32530_32557).trans <| (segR (by decide) r_32557_32587).trans <| (segR (by decide) r_32587_32624).trans <| (segR (by decide) r_32624_32650).trans <| segR (by decide) r_32650_32681

end PackLean.D44.Cubindod.KC
