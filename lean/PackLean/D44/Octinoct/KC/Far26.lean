-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f26 of the far segments 26 (v1.0.0 KR/Far26.lean), from the parts KR/Far26_q*.lean.
import PackLean.D44.Octinoct.KR.Far26_q0
import PackLean.D44.Octinoct.KR.Far26_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 23973 から歩 24866 まで（区間 30 本をつないだもの）。 -/
theorem f26 : (toks.drop 23973).foldl (wstepR P sbR) s_23973 = (toks.drop 24866).foldl (wstepR P sbR) s_24866 :=
  (segR (by decide) r_23973_24001).trans <| (segR (by decide) r_24001_24028).trans <| (segR (by decide) r_24028_24062).trans <| (segR (by decide) r_24062_24092).trans <| (segR (by decide) r_24092_24121).trans <| (segR (by decide) r_24121_24152).trans <| (segR (by decide) r_24152_24178).trans <| (segR (by decide) r_24178_24207).trans <| (segR (by decide) r_24207_24238).trans <| (segR (by decide) r_24238_24264).trans <| (segR (by decide) r_24264_24299).trans <| (segR (by decide) r_24299_24325).trans <| (segR (by decide) r_24325_24360).trans <| (segR (by decide) r_24360_24386).trans <| (segR (by decide) r_24386_24410).trans <| (segR (by decide) r_24410_24449).trans <| (segR (by decide) r_24449_24474).trans <| (segR (by decide) r_24474_24504).trans <| (segR (by decide) r_24504_24538).trans <| (segR (by decide) r_24538_24565).trans <| (segR (by decide) r_24565_24593).trans <| (segR (by decide) r_24593_24622).trans <| (segR (by decide) r_24622_24656).trans <| (segR (by decide) r_24656_24682).trans <| (segR (by decide) r_24682_24711).trans <| (segR (by decide) r_24711_24745).trans <| (segR (by decide) r_24745_24777).trans <| (segR (by decide) r_24777_24806).trans <| (segR (by decide) r_24806_24835).trans <| segR (by decide) r_24835_24866

end PackLean.D44.Octinoct.KC
