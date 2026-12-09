-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f14 of the far segments 14 (v1.0.0 KR/Far14.lean), from the parts KR/Far14_q*.lean.
import PackLean.D44.Cubindod.KR.Far14_q0
import PackLean.D44.Cubindod.KR.Far14_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 12764 から歩 13660 まで（区間 30 本をつないだもの）。 -/
theorem f14 : (toks.drop 12764).foldl (wstepR P sbR) s_12764 = (toks.drop 13660).foldl (wstepR P sbR) s_13660 :=
  (segR (by decide) r_12764_12793).trans <| (segR (by decide) r_12793_12821).trans <| (segR (by decide) r_12821_12852).trans <| (segR (by decide) r_12852_12880).trans <| (segR (by decide) r_12880_12912).trans <| (segR (by decide) r_12912_12937).trans <| (segR (by decide) r_12937_12972).trans <| (segR (by decide) r_12972_12998).trans <| (segR (by decide) r_12998_13035).trans <| (segR (by decide) r_13035_13064).trans <| (segR (by decide) r_13064_13093).trans <| (segR (by decide) r_13093_13124).trans <| (segR (by decide) r_13124_13155).trans <| (segR (by decide) r_13155_13180).trans <| (segR (by decide) r_13180_13213).trans <| (segR (by decide) r_13213_13244).trans <| (segR (by decide) r_13244_13272).trans <| (segR (by decide) r_13272_13305).trans <| (segR (by decide) r_13305_13335).trans <| (segR (by decide) r_13335_13364).trans <| (segR (by decide) r_13364_13391).trans <| (segR (by decide) r_13391_13425).trans <| (segR (by decide) r_13425_13454).trans <| (segR (by decide) r_13454_13483).trans <| (segR (by decide) r_13483_13516).trans <| (segR (by decide) r_13516_13541).trans <| (segR (by decide) r_13541_13572).trans <| (segR (by decide) r_13572_13602).trans <| (segR (by decide) r_13602_13631).trans <| segR (by decide) r_13631_13660

end PackLean.D44.Cubindod.KC
