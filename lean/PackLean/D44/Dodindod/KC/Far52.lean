-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f52 of the far segments 52 (v1.0.0 KR/Far52.lean), from the parts KR/Far52_q*.lean.
import PackLean.D44.Dodindod.KR.Far52_q0
import PackLean.D44.Dodindod.KR.Far52_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 49049 から歩 50044 まで（区間 30 本をつないだもの）。 -/
theorem f52 : (toks.drop 49049).foldl (wstepR P sbR) s_49049 = (toks.drop 50044).foldl (wstepR P sbR) s_50044 :=
  (segR (by decide) r_49049_49079).trans <| (segR (by decide) r_49079_49112).trans <| (segR (by decide) r_49112_49142).trans <| (segR (by decide) r_49142_49172).trans <| (segR (by decide) r_49172_49202).trans <| (segR (by decide) r_49202_49228).trans <| (segR (by decide) r_49228_49260).trans <| (segR (by decide) r_49260_49289).trans <| (segR (by decide) r_49289_49321).trans <| (segR (by decide) r_49321_49353).trans <| (segR (by decide) r_49353_49399).trans <| (segR (by decide) r_49399_49428).trans <| (segR (by decide) r_49428_49457).trans <| (segR (by decide) r_49457_49486).trans <| (segR (by decide) r_49486_49517).trans <| (segR (by decide) r_49517_49544).trans <| (segR (by decide) r_49544_49581).trans <| (segR (by decide) r_49581_49613).trans <| (segR (by decide) r_49613_49652).trans <| (segR (by decide) r_49652_49679).trans <| (segR (by decide) r_49679_49709).trans <| (segR (by decide) r_49709_49737).trans <| (segR (by decide) r_49737_49771).trans <| (segR (by decide) r_49771_49806).trans <| (segR (by decide) r_49806_49845).trans <| (segR (by decide) r_49845_49885).trans <| (segR (by decide) r_49885_49921).trans <| (segR (by decide) r_49921_49952).trans <| (segR (by decide) r_49952_49997).trans <| segR (by decide) r_49997_50044

end PackLean.D44.Dodindod.KC
