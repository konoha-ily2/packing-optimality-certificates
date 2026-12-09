-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f85 of the far segments 85 (v1.0.0 KR/Far85.lean), from the parts KR/Far85_q*.lean.
import PackLean.D44.Cubindod.KR.Far85_q0
import PackLean.D44.Cubindod.KR.Far85_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 77049 から歩 77947 まで（区間 30 本をつないだもの）。 -/
theorem f85 : (toks.drop 77049).foldl (wstepR P sbR) s_77049 = (toks.drop 77947).foldl (wstepR P sbR) s_77947 :=
  (segR (by decide) r_77049_77076).trans <| (segR (by decide) r_77076_77109).trans <| (segR (by decide) r_77109_77136).trans <| (segR (by decide) r_77136_77168).trans <| (segR (by decide) r_77168_77196).trans <| (segR (by decide) r_77196_77223).trans <| (segR (by decide) r_77223_77257).trans <| (segR (by decide) r_77257_77286).trans <| (segR (by decide) r_77286_77314).trans <| (segR (by decide) r_77314_77345).trans <| (segR (by decide) r_77345_77372).trans <| (segR (by decide) r_77372_77408).trans <| (segR (by decide) r_77408_77441).trans <| (segR (by decide) r_77441_77467).trans <| (segR (by decide) r_77467_77499).trans <| (segR (by decide) r_77499_77527).trans <| (segR (by decide) r_77527_77556).trans <| (segR (by decide) r_77556_77587).trans <| (segR (by decide) r_77587_77614).trans <| (segR (by decide) r_77614_77644).trans <| (segR (by decide) r_77644_77675).trans <| (segR (by decide) r_77675_77704).trans <| (segR (by decide) r_77704_77736).trans <| (segR (by decide) r_77736_77762).trans <| (segR (by decide) r_77762_77792).trans <| (segR (by decide) r_77792_77828).trans <| (segR (by decide) r_77828_77856).trans <| (segR (by decide) r_77856_77886).trans <| (segR (by decide) r_77886_77914).trans <| segR (by decide) r_77914_77947

end PackLean.D44.Cubindod.KC
