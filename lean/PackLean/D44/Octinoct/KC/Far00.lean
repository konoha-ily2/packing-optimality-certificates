-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f00 of the far segments 00 (v1.0.0 KR/Far00.lean), from the parts KR/Far00_q*.lean.
import PackLean.D44.Octinoct.KR.Far00_q0
import PackLean.D44.Octinoct.KR.Far00_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 0 から歩 1162 まで（区間 30 本をつないだもの）。 -/
theorem f00 : (toks.drop 0).foldl (wstepR P sbR) s_0 = (toks.drop 1162).foldl (wstepR P sbR) s_1162 :=
  (segR (by decide) r_0_70).trans <| (segR (by decide) r_70_112).trans <| (segR (by decide) r_112_142).trans <| (segR (by decide) r_142_172).trans <| (segR (by decide) r_172_229).trans <| (segR (by decide) r_229_265).trans <| (segR (by decide) r_265_314).trans <| (segR (by decide) r_314_354).trans <| (segR (by decide) r_354_391).trans <| (segR (by decide) r_391_421).trans <| (segR (by decide) r_421_451).trans <| (segR (by decide) r_451_480).trans <| (segR (by decide) r_480_521).trans <| (segR (by decide) r_521_572).trans <| (segR (by decide) r_572_612).trans <| (segR (by decide) r_612_649).trans <| (segR (by decide) r_649_681).trans <| (segR (by decide) r_681_721).trans <| (segR (by decide) r_721_757).trans <| (segR (by decide) r_757_787).trans <| (segR (by decide) r_787_816).trans <| (segR (by decide) r_816_843).trans <| (segR (by decide) r_843_880).trans <| (segR (by decide) r_880_909).trans <| (segR (by decide) r_909_969).trans <| (segR (by decide) r_969_1010).trans <| (segR (by decide) r_1010_1044).trans <| (segR (by decide) r_1044_1087).trans <| (segR (by decide) r_1087_1126).trans <| segR (by decide) r_1126_1162

end PackLean.D44.Octinoct.KC
