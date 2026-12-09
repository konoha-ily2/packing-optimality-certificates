-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f38 of the far segments 38 (v1.0.0 KR/Far38.lean), from the parts KR/Far38_q*.lean.
import PackLean.D44.Dodindod.KR.Far38_q0
import PackLean.D44.Dodindod.KR.Far38_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 36133 から歩 37120 まで（区間 30 本をつないだもの）。 -/
theorem f38 : (toks.drop 36133).foldl (wstepR P sbR) s_36133 = (toks.drop 37120).foldl (wstepR P sbR) s_37120 :=
  (segR (by decide) r_36133_36163).trans <| (segR (by decide) r_36163_36193).trans <| (segR (by decide) r_36193_36224).trans <| (segR (by decide) r_36224_36254).trans <| (segR (by decide) r_36254_36281).trans <| (segR (by decide) r_36281_36321).trans <| (segR (by decide) r_36321_36350).trans <| (segR (by decide) r_36350_36389).trans <| (segR (by decide) r_36389_36418).trans <| (segR (by decide) r_36418_36457).trans <| (segR (by decide) r_36457_36491).trans <| (segR (by decide) r_36491_36533).trans <| (segR (by decide) r_36533_36574).trans <| (segR (by decide) r_36574_36610).trans <| (segR (by decide) r_36610_36640).trans <| (segR (by decide) r_36640_36670).trans <| (segR (by decide) r_36670_36700).trans <| (segR (by decide) r_36700_36728).trans <| (segR (by decide) r_36728_36760).trans <| (segR (by decide) r_36760_36789).trans <| (segR (by decide) r_36789_36826).trans <| (segR (by decide) r_36826_36855).trans <| (segR (by decide) r_36855_36889).trans <| (segR (by decide) r_36889_36918).trans <| (segR (by decide) r_36918_36948).trans <| (segR (by decide) r_36948_36979).trans <| (segR (by decide) r_36979_37008).trans <| (segR (by decide) r_37008_37060).trans <| (segR (by decide) r_37060_37087).trans <| segR (by decide) r_37087_37120

end PackLean.D44.Dodindod.KC
