-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f28 of the far segments 28 (v1.0.0 KR/Far28.lean), from the parts KR/Far28_q*.lean.
import PackLean.D44.Cubindod.KR.Far28_q0
import PackLean.D44.Cubindod.KR.Far28_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 25451 から歩 26364 まで（区間 30 本をつないだもの）。 -/
theorem f28 : (toks.drop 25451).foldl (wstepR P sbR) s_25451 = (toks.drop 26364).foldl (wstepR P sbR) s_26364 :=
  (segR (by decide) r_25451_25488).trans <| (segR (by decide) r_25488_25519).trans <| (segR (by decide) r_25519_25557).trans <| (segR (by decide) r_25557_25586).trans <| (segR (by decide) r_25586_25614).trans <| (segR (by decide) r_25614_25642).trans <| (segR (by decide) r_25642_25675).trans <| (segR (by decide) r_25675_25707).trans <| (segR (by decide) r_25707_25736).trans <| (segR (by decide) r_25736_25766).trans <| (segR (by decide) r_25766_25794).trans <| (segR (by decide) r_25794_25825).trans <| (segR (by decide) r_25825_25854).trans <| (segR (by decide) r_25854_25886).trans <| (segR (by decide) r_25886_25915).trans <| (segR (by decide) r_25915_25944).trans <| (segR (by decide) r_25944_25973).trans <| (segR (by decide) r_25973_26005).trans <| (segR (by decide) r_26005_26034).trans <| (segR (by decide) r_26034_26066).trans <| (segR (by decide) r_26066_26097).trans <| (segR (by decide) r_26097_26125).trans <| (segR (by decide) r_26125_26155).trans <| (segR (by decide) r_26155_26187).trans <| (segR (by decide) r_26187_26217).trans <| (segR (by decide) r_26217_26246).trans <| (segR (by decide) r_26246_26275).trans <| (segR (by decide) r_26275_26309).trans <| (segR (by decide) r_26309_26334).trans <| segR (by decide) r_26334_26364

end PackLean.D44.Cubindod.KC
