-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f72 of the far segments 72 (v1.0.0 KR/Far72.lean), from the parts KR/Far72_q*.lean.
import PackLean.D44.Cubindod.KR.Far72_q0
import PackLean.D44.Cubindod.KR.Far72_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 65365 から歩 66264 まで（区間 30 本をつないだもの）。 -/
theorem f72 : (toks.drop 65365).foldl (wstepR P sbR) s_65365 = (toks.drop 66264).foldl (wstepR P sbR) s_66264 :=
  (segR (by decide) r_65365_65394).trans <| (segR (by decide) r_65394_65430).trans <| (segR (by decide) r_65430_65455).trans <| (segR (by decide) r_65455_65487).trans <| (segR (by decide) r_65487_65513).trans <| (segR (by decide) r_65513_65545).trans <| (segR (by decide) r_65545_65574).trans <| (segR (by decide) r_65574_65605).trans <| (segR (by decide) r_65605_65636).trans <| (segR (by decide) r_65636_65664).trans <| (segR (by decide) r_65664_65697).trans <| (segR (by decide) r_65697_65726).trans <| (segR (by decide) r_65726_65755).trans <| (segR (by decide) r_65755_65786).trans <| (segR (by decide) r_65786_65814).trans <| (segR (by decide) r_65814_65848).trans <| (segR (by decide) r_65848_65876).trans <| (segR (by decide) r_65876_65906).trans <| (segR (by decide) r_65906_65936).trans <| (segR (by decide) r_65936_65965).trans <| (segR (by decide) r_65965_65998).trans <| (segR (by decide) r_65998_66028).trans <| (segR (by decide) r_66028_66056).trans <| (segR (by decide) r_66056_66086).trans <| (segR (by decide) r_66086_66116).trans <| (segR (by decide) r_66116_66145).trans <| (segR (by decide) r_66145_66175).trans <| (segR (by decide) r_66175_66201).trans <| (segR (by decide) r_66201_66235).trans <| segR (by decide) r_66235_66264

end PackLean.D44.Cubindod.KC
