-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f31 of the far segments 31 (v1.0.0 KR/Far31.lean), from the parts KR/Far31_q*.lean.
import PackLean.D44.Octinoct.KR.Far31_q0
import PackLean.D44.Octinoct.KR.Far31_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 28681 から歩 29581 まで（区間 30 本をつないだもの）。 -/
theorem f31 : (toks.drop 28681).foldl (wstepR P sbR) s_28681 = (toks.drop 29581).foldl (wstepR P sbR) s_29581 :=
  (segR (by decide) r_28681_28711).trans <| (segR (by decide) r_28711_28739).trans <| (segR (by decide) r_28739_28770).trans <| (segR (by decide) r_28770_28800).trans <| (segR (by decide) r_28800_28828).trans <| (segR (by decide) r_28828_28858).trans <| (segR (by decide) r_28858_28888).trans <| (segR (by decide) r_28888_28920).trans <| (segR (by decide) r_28920_28948).trans <| (segR (by decide) r_28948_28980).trans <| (segR (by decide) r_28980_29009).trans <| (segR (by decide) r_29009_29040).trans <| (segR (by decide) r_29040_29068).trans <| (segR (by decide) r_29068_29096).trans <| (segR (by decide) r_29096_29129).trans <| (segR (by decide) r_29129_29160).trans <| (segR (by decide) r_29160_29189).trans <| (segR (by decide) r_29189_29219).trans <| (segR (by decide) r_29219_29248).trans <| (segR (by decide) r_29248_29279).trans <| (segR (by decide) r_29279_29309).trans <| (segR (by decide) r_29309_29341).trans <| (segR (by decide) r_29341_29370).trans <| (segR (by decide) r_29370_29397).trans <| (segR (by decide) r_29397_29428).trans <| (segR (by decide) r_29428_29462).trans <| (segR (by decide) r_29462_29486).trans <| (segR (by decide) r_29486_29517).trans <| (segR (by decide) r_29517_29546).trans <| segR (by decide) r_29546_29581

end PackLean.D44.Octinoct.KC
