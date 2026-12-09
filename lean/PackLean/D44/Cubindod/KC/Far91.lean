-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f91 of the far segments 91 (v1.0.0 KR/Far91.lean), from the parts KR/Far91_q*.lean.
import PackLean.D44.Cubindod.KR.Far91_q0
import PackLean.D44.Cubindod.KR.Far91_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 82440 から歩 83337 まで（区間 30 本をつないだもの）。 -/
theorem f91 : (toks.drop 82440).foldl (wstepR P sbR) s_82440 = (toks.drop 83337).foldl (wstepR P sbR) s_83337 :=
  (segR (by decide) r_82440_82470).trans <| (segR (by decide) r_82470_82501).trans <| (segR (by decide) r_82501_82530).trans <| (segR (by decide) r_82530_82559).trans <| (segR (by decide) r_82559_82588).trans <| (segR (by decide) r_82588_82618).trans <| (segR (by decide) r_82618_82645).trans <| (segR (by decide) r_82645_82675).trans <| (segR (by decide) r_82675_82705).trans <| (segR (by decide) r_82705_82739).trans <| (segR (by decide) r_82739_82770).trans <| (segR (by decide) r_82770_82798).trans <| (segR (by decide) r_82798_82824).trans <| (segR (by decide) r_82824_82857).trans <| (segR (by decide) r_82857_82883).trans <| (segR (by decide) r_82883_82917).trans <| (segR (by decide) r_82917_82949).trans <| (segR (by decide) r_82949_82977).trans <| (segR (by decide) r_82977_83006).trans <| (segR (by decide) r_83006_83039).trans <| (segR (by decide) r_83039_83071).trans <| (segR (by decide) r_83071_83097).trans <| (segR (by decide) r_83097_83128).trans <| (segR (by decide) r_83128_83158).trans <| (segR (by decide) r_83158_83188).trans <| (segR (by decide) r_83188_83219).trans <| (segR (by decide) r_83219_83249).trans <| (segR (by decide) r_83249_83280).trans <| (segR (by decide) r_83280_83306).trans <| segR (by decide) r_83306_83337

end PackLean.D44.Cubindod.KC
