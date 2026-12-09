-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f21 of the far segments 21 (v1.0.0 KR/Far21.lean), from the parts KR/Far21_q*.lean.
import PackLean.D44.Icoinico.KR.Far21_q0
import PackLean.D44.Icoinico.KR.Far21_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 19105 から歩 20005 まで（区間 30 本をつないだもの）。 -/
theorem f21 : (toks.drop 19105).foldl (wstepR P sbR) s_19105 = (toks.drop 20005).foldl (wstepR P sbR) s_20005 :=
  (segR (by decide) r_19105_19132).trans <| (segR (by decide) r_19132_19161).trans <| (segR (by decide) r_19161_19193).trans <| (segR (by decide) r_19193_19225).trans <| (segR (by decide) r_19225_19252).trans <| (segR (by decide) r_19252_19286).trans <| (segR (by decide) r_19286_19312).trans <| (segR (by decide) r_19312_19345).trans <| (segR (by decide) r_19345_19376).trans <| (segR (by decide) r_19376_19403).trans <| (segR (by decide) r_19403_19434).trans <| (segR (by decide) r_19434_19463).trans <| (segR (by decide) r_19463_19493).trans <| (segR (by decide) r_19493_19521).trans <| (segR (by decide) r_19521_19550).trans <| (segR (by decide) r_19550_19583).trans <| (segR (by decide) r_19583_19611).trans <| (segR (by decide) r_19611_19647).trans <| (segR (by decide) r_19647_19679).trans <| (segR (by decide) r_19679_19712).trans <| (segR (by decide) r_19712_19740).trans <| (segR (by decide) r_19740_19770).trans <| (segR (by decide) r_19770_19800).trans <| (segR (by decide) r_19800_19828).trans <| (segR (by decide) r_19828_19859).trans <| (segR (by decide) r_19859_19889).trans <| (segR (by decide) r_19889_19917).trans <| (segR (by decide) r_19917_19946).trans <| (segR (by decide) r_19946_19975).trans <| segR (by decide) r_19975_20005

end PackLean.D44.Icoinico.KC
