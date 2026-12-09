-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f33 of the far segments 33 (v1.0.0 KR/Far33.lean), from the parts KR/Far33_q*.lean.
import PackLean.D44.Cubindod.KR.Far33_q0
import PackLean.D44.Cubindod.KR.Far33_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 29973 から歩 30876 まで（区間 30 本をつないだもの）。 -/
theorem f33 : (toks.drop 29973).foldl (wstepR P sbR) s_29973 = (toks.drop 30876).foldl (wstepR P sbR) s_30876 :=
  (segR (by decide) r_29973_30005).trans <| (segR (by decide) r_30005_30035).trans <| (segR (by decide) r_30035_30066).trans <| (segR (by decide) r_30066_30095).trans <| (segR (by decide) r_30095_30125).trans <| (segR (by decide) r_30125_30154).trans <| (segR (by decide) r_30154_30183).trans <| (segR (by decide) r_30183_30215).trans <| (segR (by decide) r_30215_30245).trans <| (segR (by decide) r_30245_30273).trans <| (segR (by decide) r_30273_30304).trans <| (segR (by decide) r_30304_30337).trans <| (segR (by decide) r_30337_30366).trans <| (segR (by decide) r_30366_30394).trans <| (segR (by decide) r_30394_30424).trans <| (segR (by decide) r_30424_30457).trans <| (segR (by decide) r_30457_30483).trans <| (segR (by decide) r_30483_30512).trans <| (segR (by decide) r_30512_30544).trans <| (segR (by decide) r_30544_30576).trans <| (segR (by decide) r_30576_30606).trans <| (segR (by decide) r_30606_30634).trans <| (segR (by decide) r_30634_30666).trans <| (segR (by decide) r_30666_30697).trans <| (segR (by decide) r_30697_30725).trans <| (segR (by decide) r_30725_30757).trans <| (segR (by decide) r_30757_30787).trans <| (segR (by decide) r_30787_30817).trans <| (segR (by decide) r_30817_30845).trans <| segR (by decide) r_30845_30876

end PackLean.D44.Cubindod.KC
