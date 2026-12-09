-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f42 of the far segments 42 (v1.0.0 KR/Far42.lean), from the parts KR/Far42_q*.lean.
import PackLean.D44.Cubindod.KR.Far42_q0
import PackLean.D44.Cubindod.KR.Far42_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 38181 から歩 39098 まで（区間 30 本をつないだもの）。 -/
theorem f42 : (toks.drop 38181).foldl (wstepR P sbR) s_38181 = (toks.drop 39098).foldl (wstepR P sbR) s_39098 :=
  (segR (by decide) r_38181_38210).trans <| (segR (by decide) r_38210_38241).trans <| (segR (by decide) r_38241_38272).trans <| (segR (by decide) r_38272_38303).trans <| (segR (by decide) r_38303_38333).trans <| (segR (by decide) r_38333_38364).trans <| (segR (by decide) r_38364_38394).trans <| (segR (by decide) r_38394_38426).trans <| (segR (by decide) r_38426_38457).trans <| (segR (by decide) r_38457_38486).trans <| (segR (by decide) r_38486_38517).trans <| (segR (by decide) r_38517_38547).trans <| (segR (by decide) r_38547_38579).trans <| (segR (by decide) r_38579_38610).trans <| (segR (by decide) r_38610_38639).trans <| (segR (by decide) r_38639_38670).trans <| (segR (by decide) r_38670_38700).trans <| (segR (by decide) r_38700_38732).trans <| (segR (by decide) r_38732_38763).trans <| (segR (by decide) r_38763_38792).trans <| (segR (by decide) r_38792_38823).trans <| (segR (by decide) r_38823_38853).trans <| (segR (by decide) r_38853_38885).trans <| (segR (by decide) r_38885_38916).trans <| (segR (by decide) r_38916_38945).trans <| (segR (by decide) r_38945_38976).trans <| (segR (by decide) r_38976_39006).trans <| (segR (by decide) r_39006_39038).trans <| (segR (by decide) r_39038_39069).trans <| segR (by decide) r_39069_39098

end PackLean.D44.Cubindod.KC
