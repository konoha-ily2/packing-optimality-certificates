-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f18 of the far segments 18 (v1.0.0 KR/Far18.lean), from the parts KR/Far18_q*.lean.
import PackLean.D44.Octinoct.KR.Far18_q0
import PackLean.D44.Octinoct.KR.Far18_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 16649 から歩 17548 まで（区間 30 本をつないだもの）。 -/
theorem f18 : (toks.drop 16649).foldl (wstepR P sbR) s_16649 = (toks.drop 17548).foldl (wstepR P sbR) s_17548 :=
  (segR (by decide) r_16649_16680).trans <| (segR (by decide) r_16680_16711).trans <| (segR (by decide) r_16711_16741).trans <| (segR (by decide) r_16741_16771).trans <| (segR (by decide) r_16771_16801).trans <| (segR (by decide) r_16801_16829).trans <| (segR (by decide) r_16829_16863).trans <| (segR (by decide) r_16863_16889).trans <| (segR (by decide) r_16889_16918).trans <| (segR (by decide) r_16918_16950).trans <| (segR (by decide) r_16950_16981).trans <| (segR (by decide) r_16981_17007).trans <| (segR (by decide) r_17007_17041).trans <| (segR (by decide) r_17041_17071).trans <| (segR (by decide) r_17071_17099).trans <| (segR (by decide) r_17099_17129).trans <| (segR (by decide) r_17129_17159).trans <| (segR (by decide) r_17159_17190).trans <| (segR (by decide) r_17190_17219).trans <| (segR (by decide) r_17219_17249).trans <| (segR (by decide) r_17249_17279).trans <| (segR (by decide) r_17279_17308).trans <| (segR (by decide) r_17308_17343).trans <| (segR (by decide) r_17343_17369).trans <| (segR (by decide) r_17369_17398).trans <| (segR (by decide) r_17398_17426).trans <| (segR (by decide) r_17426_17454).trans <| (segR (by decide) r_17454_17493).trans <| (segR (by decide) r_17493_17524).trans <| segR (by decide) r_17524_17548

end PackLean.D44.Octinoct.KC
