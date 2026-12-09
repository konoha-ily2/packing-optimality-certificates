-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f40 of the far segments 40 (v1.0.0 KR/Far40.lean), from the parts KR/Far40_q*.lean.
import PackLean.D44.Dodindod.KR.Far40_q0
import PackLean.D44.Dodindod.KR.Far40_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 38184 から歩 39105 まで（区間 30 本をつないだもの）。 -/
theorem f40 : (toks.drop 38184).foldl (wstepR P sbR) s_38184 = (toks.drop 39105).foldl (wstepR P sbR) s_39105 :=
  (segR (by decide) r_38184_38213).trans <| (segR (by decide) r_38213_38242).trans <| (segR (by decide) r_38242_38277).trans <| (segR (by decide) r_38277_38325).trans <| (segR (by decide) r_38325_38356).trans <| (segR (by decide) r_38356_38384).trans <| (segR (by decide) r_38384_38415).trans <| (segR (by decide) r_38415_38444).trans <| (segR (by decide) r_38444_38475).trans <| (segR (by decide) r_38475_38504).trans <| (segR (by decide) r_38504_38534).trans <| (segR (by decide) r_38534_38562).trans <| (segR (by decide) r_38562_38596).trans <| (segR (by decide) r_38596_38624).trans <| (segR (by decide) r_38624_38655).trans <| (segR (by decide) r_38655_38687).trans <| (segR (by decide) r_38687_38715).trans <| (segR (by decide) r_38715_38745).trans <| (segR (by decide) r_38745_38776).trans <| (segR (by decide) r_38776_38806).trans <| (segR (by decide) r_38806_38835).trans <| (segR (by decide) r_38835_38864).trans <| (segR (by decide) r_38864_38898).trans <| (segR (by decide) r_38898_38926).trans <| (segR (by decide) r_38926_38957).trans <| (segR (by decide) r_38957_38987).trans <| (segR (by decide) r_38987_39015).trans <| (segR (by decide) r_39015_39047).trans <| (segR (by decide) r_39047_39076).trans <| segR (by decide) r_39076_39105

end PackLean.D44.Dodindod.KC
