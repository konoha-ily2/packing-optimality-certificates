-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f63 of the far segments 63 (v1.0.0 KR/Far63.lean), from the parts KR/Far63_q*.lean.
import PackLean.D44.Cubindod.KR.Far63_q0
import PackLean.D44.Cubindod.KR.Far63_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 57263 から歩 58171 まで（区間 30 本をつないだもの）。 -/
theorem f63 : (toks.drop 57263).foldl (wstepR P sbR) s_57263 = (toks.drop 58171).foldl (wstepR P sbR) s_58171 :=
  (segR (by decide) r_57263_57296).trans <| (segR (by decide) r_57296_57328).trans <| (segR (by decide) r_57328_57358).trans <| (segR (by decide) r_57358_57392).trans <| (segR (by decide) r_57392_57418).trans <| (segR (by decide) r_57418_57448).trans <| (segR (by decide) r_57448_57478).trans <| (segR (by decide) r_57478_57506).trans <| (segR (by decide) r_57506_57540).trans <| (segR (by decide) r_57540_57566).trans <| (segR (by decide) r_57566_57597).trans <| (segR (by decide) r_57597_57630).trans <| (segR (by decide) r_57630_57657).trans <| (segR (by decide) r_57657_57690).trans <| (segR (by decide) r_57690_57718).trans <| (segR (by decide) r_57718_57747).trans <| (segR (by decide) r_57747_57776).trans <| (segR (by decide) r_57776_57807).trans <| (segR (by decide) r_57807_57838).trans <| (segR (by decide) r_57838_57868).trans <| (segR (by decide) r_57868_57899).trans <| (segR (by decide) r_57899_57928).trans <| (segR (by decide) r_57928_57958).trans <| (segR (by decide) r_57958_57990).trans <| (segR (by decide) r_57990_58016).trans <| (segR (by decide) r_58016_58043).trans <| (segR (by decide) r_58043_58079).trans <| (segR (by decide) r_58079_58110).trans <| (segR (by decide) r_58110_58138).trans <| segR (by decide) r_58138_58171

end PackLean.D44.Cubindod.KC
