-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f56 of the far segments 56 (v1.0.0 KR/Far56.lean), from the parts KR/Far56_q*.lean.
import PackLean.D44.Icoinico.KR.Far56_q0
import PackLean.D44.Icoinico.KR.Far56_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 51197 から歩 52095 まで（区間 30 本をつないだもの）。 -/
theorem f56 : (toks.drop 51197).foldl (wstepR P sbR) s_51197 = (toks.drop 52095).foldl (wstepR P sbR) s_52095 :=
  (segR (by decide) r_51197_51225).trans <| (segR (by decide) r_51225_51254).trans <| (segR (by decide) r_51254_51284).trans <| (segR (by decide) r_51284_51315).trans <| (segR (by decide) r_51315_51346).trans <| (segR (by decide) r_51346_51374).trans <| (segR (by decide) r_51374_51407).trans <| (segR (by decide) r_51407_51433).trans <| (segR (by decide) r_51433_51463).trans <| (segR (by decide) r_51463_51491).trans <| (segR (by decide) r_51491_51523).trans <| (segR (by decide) r_51523_51555).trans <| (segR (by decide) r_51555_51582).trans <| (segR (by decide) r_51582_51613).trans <| (segR (by decide) r_51613_51644).trans <| (segR (by decide) r_51644_51670).trans <| (segR (by decide) r_51670_51702).trans <| (segR (by decide) r_51702_51733).trans <| (segR (by decide) r_51733_51762).trans <| (segR (by decide) r_51762_51791).trans <| (segR (by decide) r_51791_51828).trans <| (segR (by decide) r_51828_51854).trans <| (segR (by decide) r_51854_51884).trans <| (segR (by decide) r_51884_51913).trans <| (segR (by decide) r_51913_51945).trans <| (segR (by decide) r_51945_51974).trans <| (segR (by decide) r_51974_52002).trans <| (segR (by decide) r_52002_52032).trans <| (segR (by decide) r_52032_52062).trans <| segR (by decide) r_52062_52095

end PackLean.D44.Icoinico.KC
