-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f37 of the far segments 37 (v1.0.0 KR/Far37.lean), from the parts KR/Far37_q*.lean.
import PackLean.D44.Icoinico.KR.Far37_q0
import PackLean.D44.Icoinico.KR.Far37_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 33508 から歩 34406 まで（区間 30 本をつないだもの）。 -/
theorem f37 : (toks.drop 33508).foldl (wstepR P sbR) s_33508 = (toks.drop 34406).foldl (wstepR P sbR) s_34406 :=
  (segR (by decide) r_33508_33535).trans <| (segR (by decide) r_33535_33568).trans <| (segR (by decide) r_33568_33597).trans <| (segR (by decide) r_33597_33623).trans <| (segR (by decide) r_33623_33652).trans <| (segR (by decide) r_33652_33680).trans <| (segR (by decide) r_33680_33719).trans <| (segR (by decide) r_33719_33748).trans <| (segR (by decide) r_33748_33779).trans <| (segR (by decide) r_33779_33808).trans <| (segR (by decide) r_33808_33838).trans <| (segR (by decide) r_33838_33864).trans <| (segR (by decide) r_33864_33895).trans <| (segR (by decide) r_33895_33927).trans <| (segR (by decide) r_33927_33954).trans <| (segR (by decide) r_33954_33982).trans <| (segR (by decide) r_33982_34010).trans <| (segR (by decide) r_34010_34040).trans <| (segR (by decide) r_34040_34074).trans <| (segR (by decide) r_34074_34107).trans <| (segR (by decide) r_34107_34136).trans <| (segR (by decide) r_34136_34164).trans <| (segR (by decide) r_34164_34191).trans <| (segR (by decide) r_34191_34223).trans <| (segR (by decide) r_34223_34259).trans <| (segR (by decide) r_34259_34287).trans <| (segR (by decide) r_34287_34317).trans <| (segR (by decide) r_34317_34346).trans <| (segR (by decide) r_34346_34375).trans <| segR (by decide) r_34375_34406

end PackLean.D44.Icoinico.KC
