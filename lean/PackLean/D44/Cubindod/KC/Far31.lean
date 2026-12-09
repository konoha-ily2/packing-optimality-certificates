-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f31 of the far segments 31 (v1.0.0 KR/Far31.lean), from the parts KR/Far31_q*.lean.
import PackLean.D44.Cubindod.KR.Far31_q0
import PackLean.D44.Cubindod.KR.Far31_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 28168 から歩 29069 まで（区間 30 本をつないだもの）。 -/
theorem f31 : (toks.drop 28168).foldl (wstepR P sbR) s_28168 = (toks.drop 29069).foldl (wstepR P sbR) s_29069 :=
  (segR (by decide) r_28168_28200).trans <| (segR (by decide) r_28200_28228).trans <| (segR (by decide) r_28228_28259).trans <| (segR (by decide) r_28259_28289).trans <| (segR (by decide) r_28289_28323).trans <| (segR (by decide) r_28323_28348).trans <| (segR (by decide) r_28348_28383).trans <| (segR (by decide) r_28383_28413).trans <| (segR (by decide) r_28413_28443).trans <| (segR (by decide) r_28443_28470).trans <| (segR (by decide) r_28470_28498).trans <| (segR (by decide) r_28498_28530).trans <| (segR (by decide) r_28530_28563).trans <| (segR (by decide) r_28563_28592).trans <| (segR (by decide) r_28592_28620).trans <| (segR (by decide) r_28620_28650).trans <| (segR (by decide) r_28650_28680).trans <| (segR (by decide) r_28680_28711).trans <| (segR (by decide) r_28711_28740).trans <| (segR (by decide) r_28740_28769).trans <| (segR (by decide) r_28769_28801).trans <| (segR (by decide) r_28801_28828).trans <| (segR (by decide) r_28828_28864).trans <| (segR (by decide) r_28864_28894).trans <| (segR (by decide) r_28894_28919).trans <| (segR (by decide) r_28919_28949).trans <| (segR (by decide) r_28949_28982).trans <| (segR (by decide) r_28982_29012).trans <| (segR (by decide) r_29012_29041).trans <| segR (by decide) r_29041_29069

end PackLean.D44.Cubindod.KC
