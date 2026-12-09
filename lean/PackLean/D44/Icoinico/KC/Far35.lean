-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f35 of the far segments 35 (v1.0.0 KR/Far35.lean), from the parts KR/Far35_q*.lean.
import PackLean.D44.Icoinico.KR.Far35_q0
import PackLean.D44.Icoinico.KR.Far35_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 31706 から歩 32604 まで（区間 30 本をつないだもの）。 -/
theorem f35 : (toks.drop 31706).foldl (wstepR P sbR) s_31706 = (toks.drop 32604).foldl (wstepR P sbR) s_32604 :=
  (segR (by decide) r_31706_31735).trans <| (segR (by decide) r_31735_31763).trans <| (segR (by decide) r_31763_31793).trans <| (segR (by decide) r_31793_31823).trans <| (segR (by decide) r_31823_31854).trans <| (segR (by decide) r_31854_31886).trans <| (segR (by decide) r_31886_31916).trans <| (segR (by decide) r_31916_31945).trans <| (segR (by decide) r_31945_31976).trans <| (segR (by decide) r_31976_32005).trans <| (segR (by decide) r_32005_32036).trans <| (segR (by decide) r_32036_32064).trans <| (segR (by decide) r_32064_32095).trans <| (segR (by decide) r_32095_32125).trans <| (segR (by decide) r_32125_32154).trans <| (segR (by decide) r_32154_32186).trans <| (segR (by decide) r_32186_32217).trans <| (segR (by decide) r_32217_32244).trans <| (segR (by decide) r_32244_32275).trans <| (segR (by decide) r_32275_32305).trans <| (segR (by decide) r_32305_32335).trans <| (segR (by decide) r_32335_32365).trans <| (segR (by decide) r_32365_32393).trans <| (segR (by decide) r_32393_32424).trans <| (segR (by decide) r_32424_32455).trans <| (segR (by decide) r_32455_32483).trans <| (segR (by decide) r_32483_32510).trans <| (segR (by decide) r_32510_32545).trans <| (segR (by decide) r_32545_32578).trans <| segR (by decide) r_32578_32604

end PackLean.D44.Icoinico.KC
