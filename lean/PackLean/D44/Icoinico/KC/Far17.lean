-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f17 of the far segments 17 (v1.0.0 KR/Far17.lean), from the parts KR/Far17_q*.lean.
import PackLean.D44.Icoinico.KR.Far17_q0
import PackLean.D44.Icoinico.KR.Far17_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 15503 から歩 16405 まで（区間 30 本をつないだもの）。 -/
theorem f17 : (toks.drop 15503).foldl (wstepR P sbR) s_15503 = (toks.drop 16405).foldl (wstepR P sbR) s_16405 :=
  (segR (by decide) r_15503_15533).trans <| (segR (by decide) r_15533_15563).trans <| (segR (by decide) r_15563_15594).trans <| (segR (by decide) r_15594_15623).trans <| (segR (by decide) r_15623_15652).trans <| (segR (by decide) r_15652_15688).trans <| (segR (by decide) r_15688_15715).trans <| (segR (by decide) r_15715_15748).trans <| (segR (by decide) r_15748_15776).trans <| (segR (by decide) r_15776_15807).trans <| (segR (by decide) r_15807_15837).trans <| (segR (by decide) r_15837_15867).trans <| (segR (by decide) r_15867_15896).trans <| (segR (by decide) r_15896_15925).trans <| (segR (by decide) r_15925_15955).trans <| (segR (by decide) r_15955_15986).trans <| (segR (by decide) r_15986_16018).trans <| (segR (by decide) r_16018_16047).trans <| (segR (by decide) r_16047_16075).trans <| (segR (by decide) r_16075_16107).trans <| (segR (by decide) r_16107_16136).trans <| (segR (by decide) r_16136_16165).trans <| (segR (by decide) r_16165_16196).trans <| (segR (by decide) r_16196_16226).trans <| (segR (by decide) r_16226_16256).trans <| (segR (by decide) r_16256_16286).trans <| (segR (by decide) r_16286_16315).trans <| (segR (by decide) r_16315_16346).trans <| (segR (by decide) r_16346_16375).trans <| segR (by decide) r_16375_16405

end PackLean.D44.Icoinico.KC
