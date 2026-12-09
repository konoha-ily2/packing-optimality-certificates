-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f24 of the far segments 24 (v1.0.0 KR/Far24.lean), from the parts KR/Far24_q*.lean.
import PackLean.D44.Dodindod.KR.Far24_q0
import PackLean.D44.Dodindod.KR.Far24_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 22662 から歩 23557 まで（区間 30 本をつないだもの）。 -/
theorem f24 : (toks.drop 22662).foldl (wstepR P sbR) s_22662 = (toks.drop 23557).foldl (wstepR P sbR) s_23557 :=
  (segR (by decide) r_22662_22689).trans <| (segR (by decide) r_22689_22723).trans <| (segR (by decide) r_22723_22749).trans <| (segR (by decide) r_22749_22776).trans <| (segR (by decide) r_22776_22811).trans <| (segR (by decide) r_22811_22840).trans <| (segR (by decide) r_22840_22869).trans <| (segR (by decide) r_22869_22900).trans <| (segR (by decide) r_22900_22931).trans <| (segR (by decide) r_22931_22961).trans <| (segR (by decide) r_22961_22991).trans <| (segR (by decide) r_22991_23020).trans <| (segR (by decide) r_23020_23051).trans <| (segR (by decide) r_23051_23080).trans <| (segR (by decide) r_23080_23109).trans <| (segR (by decide) r_23109_23139).trans <| (segR (by decide) r_23139_23172).trans <| (segR (by decide) r_23172_23199).trans <| (segR (by decide) r_23199_23231).trans <| (segR (by decide) r_23231_23260).trans <| (segR (by decide) r_23260_23288).trans <| (segR (by decide) r_23288_23320).trans <| (segR (by decide) r_23320_23350).trans <| (segR (by decide) r_23350_23381).trans <| (segR (by decide) r_23381_23412).trans <| (segR (by decide) r_23412_23441).trans <| (segR (by decide) r_23441_23468).trans <| (segR (by decide) r_23468_23499).trans <| (segR (by decide) r_23499_23530).trans <| segR (by decide) r_23530_23557

end PackLean.D44.Dodindod.KC
