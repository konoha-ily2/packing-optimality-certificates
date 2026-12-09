-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f13 of the far segments 13 (v1.0.0 KR/Far13.lean), from the parts KR/Far13_q*.lean.
import PackLean.D44.Octinoct.KR.Far13_q0
import PackLean.D44.Octinoct.KR.Far13_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 12120 から歩 13048 まで（区間 30 本をつないだもの）。 -/
theorem f13 : (toks.drop 12120).foldl (wstepR P sbR) s_12120 = (toks.drop 13048).foldl (wstepR P sbR) s_13048 :=
  (segR (by decide) r_12120_12147).trans <| (segR (by decide) r_12147_12177).trans <| (segR (by decide) r_12177_12202).trans <| (segR (by decide) r_12202_12233).trans <| (segR (by decide) r_12233_12271).trans <| (segR (by decide) r_12271_12296).trans <| (segR (by decide) r_12296_12324).trans <| (segR (by decide) r_12324_12356).trans <| (segR (by decide) r_12356_12403).trans <| (segR (by decide) r_12403_12439).trans <| (segR (by decide) r_12439_12469).trans <| (segR (by decide) r_12469_12502).trans <| (segR (by decide) r_12502_12530).trans <| (segR (by decide) r_12530_12562).trans <| (segR (by decide) r_12562_12592).trans <| (segR (by decide) r_12592_12622).trans <| (segR (by decide) r_12622_12652).trans <| (segR (by decide) r_12652_12684).trans <| (segR (by decide) r_12684_12717).trans <| (segR (by decide) r_12717_12746).trans <| (segR (by decide) r_12746_12777).trans <| (segR (by decide) r_12777_12805).trans <| (segR (by decide) r_12805_12836).trans <| (segR (by decide) r_12836_12867).trans <| (segR (by decide) r_12867_12898).trans <| (segR (by decide) r_12898_12929).trans <| (segR (by decide) r_12929_12957).trans <| (segR (by decide) r_12957_12990).trans <| (segR (by decide) r_12990_13018).trans <| segR (by decide) r_13018_13048

end PackLean.D44.Octinoct.KC
