-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f45 of the far segments 45 (v1.0.0 KR/Far45.lean), from the parts KR/Far45_q*.lean.
import PackLean.D44.Icoinico.KR.Far45_q0
import PackLean.D44.Icoinico.KR.Far45_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 41034 から歩 41957 まで（区間 30 本をつないだもの）。 -/
theorem f45 : (toks.drop 41034).foldl (wstepR P sbR) s_41034 = (toks.drop 41957).foldl (wstepR P sbR) s_41957 :=
  (segR (by decide) r_41034_41073).trans <| (segR (by decide) r_41073_41104).trans <| (segR (by decide) r_41104_41137).trans <| (segR (by decide) r_41137_41172).trans <| (segR (by decide) r_41172_41201).trans <| (segR (by decide) r_41201_41231).trans <| (segR (by decide) r_41231_41261).trans <| (segR (by decide) r_41261_41292).trans <| (segR (by decide) r_41292_41324).trans <| (segR (by decide) r_41324_41352).trans <| (segR (by decide) r_41352_41381).trans <| (segR (by decide) r_41381_41414).trans <| (segR (by decide) r_41414_41442).trans <| (segR (by decide) r_41442_41473).trans <| (segR (by decide) r_41473_41502).trans <| (segR (by decide) r_41502_41531).trans <| (segR (by decide) r_41531_41561).trans <| (segR (by decide) r_41561_41597).trans <| (segR (by decide) r_41597_41628).trans <| (segR (by decide) r_41628_41656).trans <| (segR (by decide) r_41656_41685).trans <| (segR (by decide) r_41685_41714).trans <| (segR (by decide) r_41714_41744).trans <| (segR (by decide) r_41744_41774).trans <| (segR (by decide) r_41774_41803).trans <| (segR (by decide) r_41803_41835).trans <| (segR (by decide) r_41835_41863).trans <| (segR (by decide) r_41863_41895).trans <| (segR (by decide) r_41895_41924).trans <| segR (by decide) r_41924_41957

end PackLean.D44.Icoinico.KC
