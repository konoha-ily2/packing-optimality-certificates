-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f28 of the far segments 28 (v1.0.0 KR/Far28.lean), from the parts KR/Far28_q*.lean.
import PackLean.D44.Octinoct.KR.Far28_q0
import PackLean.D44.Octinoct.KR.Far28_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 25953 から歩 26878 まで（区間 30 本をつないだもの）。 -/
theorem f28 : (toks.drop 25953).foldl (wstepR P sbR) s_25953 = (toks.drop 26878).foldl (wstepR P sbR) s_26878 :=
  (segR (by decide) r_25953_25985).trans <| (segR (by decide) r_25985_26014).trans <| (segR (by decide) r_26014_26044).trans <| (segR (by decide) r_26044_26074).trans <| (segR (by decide) r_26074_26104).trans <| (segR (by decide) r_26104_26133).trans <| (segR (by decide) r_26133_26163).trans <| (segR (by decide) r_26163_26194).trans <| (segR (by decide) r_26194_26223).trans <| (segR (by decide) r_26223_26252).trans <| (segR (by decide) r_26252_26281).trans <| (segR (by decide) r_26281_26315).trans <| (segR (by decide) r_26315_26344).trans <| (segR (by decide) r_26344_26371).trans <| (segR (by decide) r_26371_26412).trans <| (segR (by decide) r_26412_26448).trans <| (segR (by decide) r_26448_26484).trans <| (segR (by decide) r_26484_26508).trans <| (segR (by decide) r_26508_26536).trans <| (segR (by decide) r_26536_26568).trans <| (segR (by decide) r_26568_26595).trans <| (segR (by decide) r_26595_26627).trans <| (segR (by decide) r_26627_26658).trans <| (segR (by decide) r_26658_26687).trans <| (segR (by decide) r_26687_26718).trans <| (segR (by decide) r_26718_26756).trans <| (segR (by decide) r_26756_26786).trans <| (segR (by decide) r_26786_26816).trans <| (segR (by decide) r_26816_26848).trans <| segR (by decide) r_26848_26878

end PackLean.D44.Octinoct.KC
