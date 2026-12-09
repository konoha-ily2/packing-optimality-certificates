-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f53 of the far segments 53 (v1.0.0 KR/Far53.lean), from the parts KR/Far53_q*.lean.
import PackLean.D44.Icoinico.KR.Far53_q0
import PackLean.D44.Icoinico.KR.Far53_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 48249 から歩 49319 まで（区間 30 本をつないだもの）。 -/
theorem f53 : (toks.drop 48249).foldl (wstepR P sbR) s_48249 = (toks.drop 49319).foldl (wstepR P sbR) s_49319 :=
  (segR (by decide) r_48249_48280).trans <| (segR (by decide) r_48280_48315).trans <| (segR (by decide) r_48315_48385).trans <| (segR (by decide) r_48385_48416).trans <| (segR (by decide) r_48416_48448).trans <| (segR (by decide) r_48448_48479).trans <| (segR (by decide) r_48479_48518).trans <| (segR (by decide) r_48518_48560).trans <| (segR (by decide) r_48560_48587).trans <| (segR (by decide) r_48587_48620).trans <| (segR (by decide) r_48620_48648).trans <| (segR (by decide) r_48648_48681).trans <| (segR (by decide) r_48681_48709).trans <| (segR (by decide) r_48709_48741).trans <| (segR (by decide) r_48741_48768).trans <| (segR (by decide) r_48768_48799).trans <| (segR (by decide) r_48799_48832).trans <| (segR (by decide) r_48832_48865).trans <| (segR (by decide) r_48865_48901).trans <| (segR (by decide) r_48901_48960).trans <| (segR (by decide) r_48960_49001).trans <| (segR (by decide) r_49001_49039).trans <| (segR (by decide) r_49039_49071).trans <| (segR (by decide) r_49071_49113).trans <| (segR (by decide) r_49113_49157).trans <| (segR (by decide) r_49157_49185).trans <| (segR (by decide) r_49185_49224).trans <| (segR (by decide) r_49224_49260).trans <| (segR (by decide) r_49260_49293).trans <| segR (by decide) r_49293_49319

end PackLean.D44.Icoinico.KC
