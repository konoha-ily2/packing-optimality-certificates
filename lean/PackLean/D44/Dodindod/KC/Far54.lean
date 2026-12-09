-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f54 of the far segments 54 (v1.0.0 KR/Far54.lean), from the parts KR/Far54_q*.lean.
import PackLean.D44.Dodindod.KR.Far54_q0
import PackLean.D44.Dodindod.KR.Far54_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 51091 から歩 52063 まで（区間 30 本をつないだもの）。 -/
theorem f54 : (toks.drop 51091).foldl (wstepR P sbR) s_51091 = (toks.drop 52063).foldl (wstepR P sbR) s_52063 :=
  (segR (by decide) r_51091_51122).trans <| (segR (by decide) r_51122_51154).trans <| (segR (by decide) r_51154_51192).trans <| (segR (by decide) r_51192_51226).trans <| (segR (by decide) r_51226_51270).trans <| (segR (by decide) r_51270_51310).trans <| (segR (by decide) r_51310_51344).trans <| (segR (by decide) r_51344_51399).trans <| (segR (by decide) r_51399_51433).trans <| (segR (by decide) r_51433_51464).trans <| (segR (by decide) r_51464_51493).trans <| (segR (by decide) r_51493_51524).trans <| (segR (by decide) r_51524_51553).trans <| (segR (by decide) r_51553_51582).trans <| (segR (by decide) r_51582_51613).trans <| (segR (by decide) r_51613_51645).trans <| (segR (by decide) r_51645_51672).trans <| (segR (by decide) r_51672_51703).trans <| (segR (by decide) r_51703_51734).trans <| (segR (by decide) r_51734_51763).trans <| (segR (by decide) r_51763_51792).trans <| (segR (by decide) r_51792_51823).trans <| (segR (by decide) r_51823_51853).trans <| (segR (by decide) r_51853_51882).trans <| (segR (by decide) r_51882_51915).trans <| (segR (by decide) r_51915_51942).trans <| (segR (by decide) r_51942_51971).trans <| (segR (by decide) r_51971_52003).trans <| (segR (by decide) r_52003_52034).trans <| segR (by decide) r_52034_52063

end PackLean.D44.Dodindod.KC
