-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f03 of the far segments 03 (v1.0.0 KR/Far03.lean), from the parts KR/Far03_q*.lean.
import PackLean.D44.Icoinico.KR.Far03_q0
import PackLean.D44.Icoinico.KR.Far03_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 2898 から歩 3798 まで（区間 30 本をつないだもの）。 -/
theorem f03 : (toks.drop 2898).foldl (wstepR P sbR) s_2898 = (toks.drop 3798).foldl (wstepR P sbR) s_3798 :=
  (segR (by decide) r_2898_2927).trans <| (segR (by decide) r_2927_2958).trans <| (segR (by decide) r_2958_2988).trans <| (segR (by decide) r_2988_3017).trans <| (segR (by decide) r_3017_3047).trans <| (segR (by decide) r_3047_3078).trans <| (segR (by decide) r_3078_3109).trans <| (segR (by decide) r_3109_3139).trans <| (segR (by decide) r_3139_3168).trans <| (segR (by decide) r_3168_3197).trans <| (segR (by decide) r_3197_3227).trans <| (segR (by decide) r_3227_3258).trans <| (segR (by decide) r_3258_3286).trans <| (segR (by decide) r_3286_3320).trans <| (segR (by decide) r_3320_3348).trans <| (segR (by decide) r_3348_3379).trans <| (segR (by decide) r_3379_3409).trans <| (segR (by decide) r_3409_3438).trans <| (segR (by decide) r_3438_3468).trans <| (segR (by decide) r_3468_3497).trans <| (segR (by decide) r_3497_3528).trans <| (segR (by decide) r_3528_3558).trans <| (segR (by decide) r_3558_3590).trans <| (segR (by decide) r_3590_3616).trans <| (segR (by decide) r_3616_3649).trans <| (segR (by decide) r_3649_3678).trans <| (segR (by decide) r_3678_3709).trans <| (segR (by decide) r_3709_3740).trans <| (segR (by decide) r_3740_3768).trans <| segR (by decide) r_3768_3798

end PackLean.D44.Icoinico.KC
