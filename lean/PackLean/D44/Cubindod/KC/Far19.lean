-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f19 of the far segments 19 (v1.0.0 KR/Far19.lean), from the parts KR/Far19_q*.lean.
import PackLean.D44.Cubindod.KR.Far19_q0
import PackLean.D44.Cubindod.KR.Far19_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 17268 から歩 18172 まで（区間 30 本をつないだもの）。 -/
theorem f19 : (toks.drop 17268).foldl (wstepR P sbR) s_17268 = (toks.drop 18172).foldl (wstepR P sbR) s_18172 :=
  (segR (by decide) r_17268_17298).trans <| (segR (by decide) r_17298_17326).trans <| (segR (by decide) r_17326_17359).trans <| (segR (by decide) r_17359_17393).trans <| (segR (by decide) r_17393_17421).trans <| (segR (by decide) r_17421_17450).trans <| (segR (by decide) r_17450_17480).trans <| (segR (by decide) r_17480_17511).trans <| (segR (by decide) r_17511_17543).trans <| (segR (by decide) r_17543_17571).trans <| (segR (by decide) r_17571_17599).trans <| (segR (by decide) r_17599_17631).trans <| (segR (by decide) r_17631_17661).trans <| (segR (by decide) r_17661_17691).trans <| (segR (by decide) r_17691_17721).trans <| (segR (by decide) r_17721_17748).trans <| (segR (by decide) r_17748_17780).trans <| (segR (by decide) r_17780_17807).trans <| (segR (by decide) r_17807_17839).trans <| (segR (by decide) r_17839_17865).trans <| (segR (by decide) r_17865_17903).trans <| (segR (by decide) r_17903_17930).trans <| (segR (by decide) r_17930_17962).trans <| (segR (by decide) r_17962_17992).trans <| (segR (by decide) r_17992_18025).trans <| (segR (by decide) r_18025_18053).trans <| (segR (by decide) r_18053_18080).trans <| (segR (by decide) r_18080_18112).trans <| (segR (by decide) r_18112_18142).trans <| segR (by decide) r_18142_18172

end PackLean.D44.Cubindod.KC
