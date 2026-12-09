-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f52 of the far segments 52 (v1.0.0 KR/Far52.lean), from the parts KR/Far52_q*.lean.
import PackLean.D44.Icoinico.KR.Far52_q0
import PackLean.D44.Icoinico.KR.Far52_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 47355 から歩 48249 まで（区間 30 本をつないだもの）。 -/
theorem f52 : (toks.drop 47355).foldl (wstepR P sbR) s_47355 = (toks.drop 48249).foldl (wstepR P sbR) s_48249 :=
  (segR (by decide) r_47355_47385).trans <| (segR (by decide) r_47385_47414).trans <| (segR (by decide) r_47414_47443).trans <| (segR (by decide) r_47443_47475).trans <| (segR (by decide) r_47475_47504).trans <| (segR (by decide) r_47504_47532).trans <| (segR (by decide) r_47532_47564).trans <| (segR (by decide) r_47564_47593).trans <| (segR (by decide) r_47593_47624).trans <| (segR (by decide) r_47624_47653).trans <| (segR (by decide) r_47653_47685).trans <| (segR (by decide) r_47685_47713).trans <| (segR (by decide) r_47713_47746).trans <| (segR (by decide) r_47746_47777).trans <| (segR (by decide) r_47777_47805).trans <| (segR (by decide) r_47805_47835).trans <| (segR (by decide) r_47835_47863).trans <| (segR (by decide) r_47863_47893).trans <| (segR (by decide) r_47893_47924).trans <| (segR (by decide) r_47924_47953).trans <| (segR (by decide) r_47953_47982).trans <| (segR (by decide) r_47982_48015).trans <| (segR (by decide) r_48015_48042).trans <| (segR (by decide) r_48042_48075).trans <| (segR (by decide) r_48075_48103).trans <| (segR (by decide) r_48103_48134).trans <| (segR (by decide) r_48134_48161).trans <| (segR (by decide) r_48161_48193).trans <| (segR (by decide) r_48193_48223).trans <| segR (by decide) r_48223_48249

end PackLean.D44.Icoinico.KC
