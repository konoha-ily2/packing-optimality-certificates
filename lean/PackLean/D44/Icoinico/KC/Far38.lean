-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f38 of the far segments 38 (v1.0.0 KR/Far38.lean), from the parts KR/Far38_q*.lean.
import PackLean.D44.Icoinico.KR.Far38_q0
import PackLean.D44.Icoinico.KR.Far38_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 34406 から歩 35308 まで（区間 30 本をつないだもの）。 -/
theorem f38 : (toks.drop 34406).foldl (wstepR P sbR) s_34406 = (toks.drop 35308).foldl (wstepR P sbR) s_35308 :=
  (segR (by decide) r_34406_34437).trans <| (segR (by decide) r_34437_34467).trans <| (segR (by decide) r_34467_34499).trans <| (segR (by decide) r_34499_34525).trans <| (segR (by decide) r_34525_34557).trans <| (segR (by decide) r_34557_34585).trans <| (segR (by decide) r_34585_34614).trans <| (segR (by decide) r_34614_34645).trans <| (segR (by decide) r_34645_34674).trans <| (segR (by decide) r_34674_34705).trans <| (segR (by decide) r_34705_34732).trans <| (segR (by decide) r_34732_34764).trans <| (segR (by decide) r_34764_34791).trans <| (segR (by decide) r_34791_34823).trans <| (segR (by decide) r_34823_34849).trans <| (segR (by decide) r_34849_34878).trans <| (segR (by decide) r_34878_34908).trans <| (segR (by decide) r_34908_34942).trans <| (segR (by decide) r_34942_34969).trans <| (segR (by decide) r_34969_35005).trans <| (segR (by decide) r_35005_35035).trans <| (segR (by decide) r_35035_35062).trans <| (segR (by decide) r_35062_35102).trans <| (segR (by decide) r_35102_35132).trans <| (segR (by decide) r_35132_35158).trans <| (segR (by decide) r_35158_35187).trans <| (segR (by decide) r_35187_35218).trans <| (segR (by decide) r_35218_35251).trans <| (segR (by decide) r_35251_35278).trans <| segR (by decide) r_35278_35308

end PackLean.D44.Icoinico.KC
