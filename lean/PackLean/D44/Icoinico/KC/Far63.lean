-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f63 of the far segments 63 (v1.0.0 KR/Far63.lean), from the parts KR/Far63_q*.lean.
import PackLean.D44.Icoinico.KR.Far63_q0
import PackLean.D44.Icoinico.KR.Far63_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 57620 から歩 58523 まで（区間 30 本をつないだもの）。 -/
theorem f63 : (toks.drop 57620).foldl (wstepR P sbR) s_57620 = (toks.drop 58523).foldl (wstepR P sbR) s_58523 :=
  (segR (by decide) r_57620_57652).trans <| (segR (by decide) r_57652_57683).trans <| (segR (by decide) r_57683_57711).trans <| (segR (by decide) r_57711_57744).trans <| (segR (by decide) r_57744_57773).trans <| (segR (by decide) r_57773_57804).trans <| (segR (by decide) r_57804_57834).trans <| (segR (by decide) r_57834_57863).trans <| (segR (by decide) r_57863_57893).trans <| (segR (by decide) r_57893_57925).trans <| (segR (by decide) r_57925_57954).trans <| (segR (by decide) r_57954_57984).trans <| (segR (by decide) r_57984_58013).trans <| (segR (by decide) r_58013_58040).trans <| (segR (by decide) r_58040_58073).trans <| (segR (by decide) r_58073_58102).trans <| (segR (by decide) r_58102_58131).trans <| (segR (by decide) r_58131_58164).trans <| (segR (by decide) r_58164_58193).trans <| (segR (by decide) r_58193_58224).trans <| (segR (by decide) r_58224_58255).trans <| (segR (by decide) r_58255_58284).trans <| (segR (by decide) r_58284_58312).trans <| (segR (by decide) r_58312_58342).trans <| (segR (by decide) r_58342_58372).trans <| (segR (by decide) r_58372_58406).trans <| (segR (by decide) r_58406_58434).trans <| (segR (by decide) r_58434_58463).trans <| (segR (by decide) r_58463_58494).trans <| segR (by decide) r_58494_58523

end PackLean.D44.Icoinico.KC
