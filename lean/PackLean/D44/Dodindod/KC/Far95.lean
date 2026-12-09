-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f95 of the far segments 95 (v1.0.0 KR/Far95.lean), from the parts KR/Far95_q*.lean.
import PackLean.D44.Dodindod.KR.Far95_q0
import PackLean.D44.Dodindod.KR.Far95_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 88901 から歩 89862 まで（区間 30 本をつないだもの）。 -/
theorem f95 : (toks.drop 88901).foldl (wstepR P sbR) s_88901 = (toks.drop 89862).foldl (wstepR P sbR) s_89862 :=
  (segR (by decide) r_88901_88936).trans <| (segR (by decide) r_88936_88977).trans <| (segR (by decide) r_88977_89014).trans <| (segR (by decide) r_89014_89054).trans <| (segR (by decide) r_89054_89083).trans <| (segR (by decide) r_89083_89118).trans <| (segR (by decide) r_89118_89148).trans <| (segR (by decide) r_89148_89188).trans <| (segR (by decide) r_89188_89221).trans <| (segR (by decide) r_89221_89257).trans <| (segR (by decide) r_89257_89294).trans <| (segR (by decide) r_89294_89322).trans <| (segR (by decide) r_89322_89351).trans <| (segR (by decide) r_89351_89382).trans <| (segR (by decide) r_89382_89412).trans <| (segR (by decide) r_89412_89441).trans <| (segR (by decide) r_89441_89471).trans <| (segR (by decide) r_89471_89501).trans <| (segR (by decide) r_89501_89532).trans <| (segR (by decide) r_89532_89562).trans <| (segR (by decide) r_89562_89591).trans <| (segR (by decide) r_89591_89622).trans <| (segR (by decide) r_89622_89652).trans <| (segR (by decide) r_89652_89682).trans <| (segR (by decide) r_89682_89711).trans <| (segR (by decide) r_89711_89742).trans <| (segR (by decide) r_89742_89771).trans <| (segR (by decide) r_89771_89802).trans <| (segR (by decide) r_89802_89829).trans <| segR (by decide) r_89829_89862

end PackLean.D44.Dodindod.KC
