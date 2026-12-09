-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f27 of the far segments 27 (v1.0.0 KR/Far27.lean), from the parts KR/Far27_q*.lean.
import PackLean.D44.Cubindod.KR.Far27_q0
import PackLean.D44.Cubindod.KR.Far27_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 24481 から歩 25451 まで（区間 30 本をつないだもの）。 -/
theorem f27 : (toks.drop 24481).foldl (wstepR P sbR) s_24481 = (toks.drop 25451).foldl (wstepR P sbR) s_25451 :=
  (segR (by decide) r_24481_24515).trans <| (segR (by decide) r_24515_24546).trans <| (segR (by decide) r_24546_24575).trans <| (segR (by decide) r_24575_24606).trans <| (segR (by decide) r_24606_24635).trans <| (segR (by decide) r_24635_24666).trans <| (segR (by decide) r_24666_24692).trans <| (segR (by decide) r_24692_24724).trans <| (segR (by decide) r_24724_24745).trans <| (segR (by decide) r_24745_24767).trans <| (segR (by decide) r_24767_24790).trans <| (segR (by decide) r_24790_24816).trans <| (segR (by decide) r_24816_24880).trans <| (segR (by decide) r_24880_24917).trans <| (segR (by decide) r_24917_24954).trans <| (segR (by decide) r_24954_24990).trans <| (segR (by decide) r_24990_25026).trans <| (segR (by decide) r_25026_25077).trans <| (segR (by decide) r_25077_25109).trans <| (segR (by decide) r_25109_25135).trans <| (segR (by decide) r_25135_25163).trans <| (segR (by decide) r_25163_25199).trans <| (segR (by decide) r_25199_25230).trans <| (segR (by decide) r_25230_25260).trans <| (segR (by decide) r_25260_25290).trans <| (segR (by decide) r_25290_25326).trans <| (segR (by decide) r_25326_25356).trans <| (segR (by decide) r_25356_25385).trans <| (segR (by decide) r_25385_25413).trans <| segR (by decide) r_25413_25451

end PackLean.D44.Cubindod.KC
