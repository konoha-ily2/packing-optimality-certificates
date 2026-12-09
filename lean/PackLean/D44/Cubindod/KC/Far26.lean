-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f26 of the far segments 26 (v1.0.0 KR/Far26.lean), from the parts KR/Far26_q*.lean.
import PackLean.D44.Cubindod.KR.Far26_q0
import PackLean.D44.Cubindod.KR.Far26_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 23584 から歩 24481 まで（区間 30 本をつないだもの）。 -/
theorem f26 : (toks.drop 23584).foldl (wstepR P sbR) s_23584 = (toks.drop 24481).foldl (wstepR P sbR) s_24481 :=
  (segR (by decide) r_23584_23614).trans <| (segR (by decide) r_23614_23644).trans <| (segR (by decide) r_23644_23677).trans <| (segR (by decide) r_23677_23705).trans <| (segR (by decide) r_23705_23732).trans <| (segR (by decide) r_23732_23767).trans <| (segR (by decide) r_23767_23794).trans <| (segR (by decide) r_23794_23824).trans <| (segR (by decide) r_23824_23853).trans <| (segR (by decide) r_23853_23880).trans <| (segR (by decide) r_23880_23913).trans <| (segR (by decide) r_23913_23946).trans <| (segR (by decide) r_23946_23976).trans <| (segR (by decide) r_23976_24005).trans <| (segR (by decide) r_24005_24034).trans <| (segR (by decide) r_24034_24067).trans <| (segR (by decide) r_24067_24092).trans <| (segR (by decide) r_24092_24125).trans <| (segR (by decide) r_24125_24156).trans <| (segR (by decide) r_24156_24183).trans <| (segR (by decide) r_24183_24211).trans <| (segR (by decide) r_24211_24243).trans <| (segR (by decide) r_24243_24276).trans <| (segR (by decide) r_24276_24306).trans <| (segR (by decide) r_24306_24334).trans <| (segR (by decide) r_24334_24364).trans <| (segR (by decide) r_24364_24398).trans <| (segR (by decide) r_24398_24425).trans <| (segR (by decide) r_24425_24455).trans <| segR (by decide) r_24455_24481

end PackLean.D44.Cubindod.KC
