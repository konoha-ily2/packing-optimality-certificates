-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f89 of the far segments 89 (v1.0.0 KR/Far89.lean), from the parts KR/Far89_q*.lean.
import PackLean.D44.Dodindod.KR.Far89_q0
import PackLean.D44.Dodindod.KR.Far89_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 83164 から歩 84098 まで（区間 30 本をつないだもの）。 -/
theorem f89 : (toks.drop 83164).foldl (wstepR P sbR) s_83164 = (toks.drop 84098).foldl (wstepR P sbR) s_84098 :=
  (segR (by decide) r_83164_83196).trans <| (segR (by decide) r_83196_83227).trans <| (segR (by decide) r_83227_83256).trans <| (segR (by decide) r_83256_83286).trans <| (segR (by decide) r_83286_83315).trans <| (segR (by decide) r_83315_83346).trans <| (segR (by decide) r_83346_83375).trans <| (segR (by decide) r_83375_83404).trans <| (segR (by decide) r_83404_83436).trans <| (segR (by decide) r_83436_83467).trans <| (segR (by decide) r_83467_83495).trans <| (segR (by decide) r_83495_83533).trans <| (segR (by decide) r_83533_83561).trans <| (segR (by decide) r_83561_83591).trans <| (segR (by decide) r_83591_83623).trans <| (segR (by decide) r_83623_83660).trans <| (segR (by decide) r_83660_83690).trans <| (segR (by decide) r_83690_83719).trans <| (segR (by decide) r_83719_83748).trans <| (segR (by decide) r_83748_83777).trans <| (segR (by decide) r_83777_83808).trans <| (segR (by decide) r_83808_83837).trans <| (segR (by decide) r_83837_83870).trans <| (segR (by decide) r_83870_83898).trans <| (segR (by decide) r_83898_83929).trans <| (segR (by decide) r_83929_83956).trans <| (segR (by decide) r_83956_83985).trans <| (segR (by decide) r_83985_84021).trans <| (segR (by decide) r_84021_84061).trans <| segR (by decide) r_84061_84098

end PackLean.D44.Dodindod.KC
