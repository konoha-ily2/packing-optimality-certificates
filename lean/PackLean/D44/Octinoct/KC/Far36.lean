-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f36 of the far segments 36 (v1.0.0 KR/Far36.lean), from the parts KR/Far36_q*.lean.
import PackLean.D44.Octinoct.KR.Far36_q0

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 33348 から歩 33458 まで（区間 3 本をつないだもの）。 -/
theorem f36 : (toks.drop 33348).foldl (wstepR P sbR) s_33348 = (toks.drop 33458).foldl (wstepR P sbR) s_33458 :=
  (segR (by decide) r_33348_33390).trans <| (segR (by decide) r_33390_33437).trans <| segR (by decide) r_33437_33458

end PackLean.D44.Octinoct.KC
