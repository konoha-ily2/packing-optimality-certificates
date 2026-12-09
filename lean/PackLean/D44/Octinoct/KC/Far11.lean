-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f11 of the far segments 11 (v1.0.0 KR/Far11.lean), from the parts KR/Far11_q*.lean.
import PackLean.D44.Octinoct.KR.Far11_q0
import PackLean.D44.Octinoct.KR.Far11_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 10218 から歩 11209 まで（区間 30 本をつないだもの）。 -/
theorem f11 : (toks.drop 10218).foldl (wstepR P sbR) s_10218 = (toks.drop 11209).foldl (wstepR P sbR) s_11209 :=
  (segR (by decide) r_10218_10243).trans <| (segR (by decide) r_10243_10272).trans <| (segR (by decide) r_10272_10299).trans <| (segR (by decide) r_10299_10350).trans <| (segR (by decide) r_10350_10393).trans <| (segR (by decide) r_10393_10426).trans <| (segR (by decide) r_10426_10462).trans <| (segR (by decide) r_10462_10489).trans <| (segR (by decide) r_10489_10528).trans <| (segR (by decide) r_10528_10571).trans <| (segR (by decide) r_10571_10616).trans <| (segR (by decide) r_10616_10646).trans <| (segR (by decide) r_10646_10679).trans <| (segR (by decide) r_10679_10706).trans <| (segR (by decide) r_10706_10745).trans <| (segR (by decide) r_10745_10776).trans <| (segR (by decide) r_10776_10807).trans <| (segR (by decide) r_10807_10837).trans <| (segR (by decide) r_10837_10867).trans <| (segR (by decide) r_10867_10895).trans <| (segR (by decide) r_10895_10928).trans <| (segR (by decide) r_10928_10958).trans <| (segR (by decide) r_10958_10986).trans <| (segR (by decide) r_10986_11017).trans <| (segR (by decide) r_11017_11046).trans <| (segR (by decide) r_11046_11077).trans <| (segR (by decide) r_11077_11114).trans <| (segR (by decide) r_11114_11148).trans <| (segR (by decide) r_11148_11179).trans <| segR (by decide) r_11179_11209

end PackLean.D44.Octinoct.KC
