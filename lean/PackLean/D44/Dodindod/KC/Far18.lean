-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f18 of the far segments 18 (v1.0.0 KR/Far18.lean), from the parts KR/Far18_q*.lean.
import PackLean.D44.Dodindod.KR.Far18_q0
import PackLean.D44.Dodindod.KR.Far18_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 17065 から歩 18053 まで（区間 30 本をつないだもの）。 -/
theorem f18 : (toks.drop 17065).foldl (wstepR P sbR) s_17065 = (toks.drop 18053).foldl (wstepR P sbR) s_18053 :=
  (segR (by decide) r_17065_17096).trans <| (segR (by decide) r_17096_17129).trans <| (segR (by decide) r_17129_17159).trans <| (segR (by decide) r_17159_17188).trans <| (segR (by decide) r_17188_17220).trans <| (segR (by decide) r_17220_17249).trans <| (segR (by decide) r_17249_17279).trans <| (segR (by decide) r_17279_17309).trans <| (segR (by decide) r_17309_17340).trans <| (segR (by decide) r_17340_17368).trans <| (segR (by decide) r_17368_17397).trans <| (segR (by decide) r_17397_17424).trans <| (segR (by decide) r_17424_17459).trans <| (segR (by decide) r_17459_17488).trans <| (segR (by decide) r_17488_17518).trans <| (segR (by decide) r_17518_17554).trans <| (segR (by decide) r_17554_17586).trans <| (segR (by decide) r_17586_17614).trans <| (segR (by decide) r_17614_17651).trans <| (segR (by decide) r_17651_17676).trans <| (segR (by decide) r_17676_17707).trans <| (segR (by decide) r_17707_17738).trans <| (segR (by decide) r_17738_17773).trans <| (segR (by decide) r_17773_17806).trans <| (segR (by decide) r_17806_17857).trans <| (segR (by decide) r_17857_17893).trans <| (segR (by decide) r_17893_17945).trans <| (segR (by decide) r_17945_17978).trans <| (segR (by decide) r_17978_18010).trans <| segR (by decide) r_18010_18053

end PackLean.D44.Dodindod.KC
