-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f58 of the far segments 58 (v1.0.0 KR/Far58.lean), from the parts KR/Far58_q*.lean.
import PackLean.D44.Dodindod.KR.Far58_q0
import PackLean.D44.Dodindod.KR.Far58_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 54814 から歩 55713 まで（区間 30 本をつないだもの）。 -/
theorem f58 : (toks.drop 54814).foldl (wstepR P sbR) s_54814 = (toks.drop 55713).foldl (wstepR P sbR) s_55713 :=
  (segR (by decide) r_54814_54841).trans <| (segR (by decide) r_54841_54875).trans <| (segR (by decide) r_54875_54903).trans <| (segR (by decide) r_54903_54933).trans <| (segR (by decide) r_54933_54963).trans <| (segR (by decide) r_54963_54995).trans <| (segR (by decide) r_54995_55024).trans <| (segR (by decide) r_55024_55053).trans <| (segR (by decide) r_55053_55084).trans <| (segR (by decide) r_55084_55115).trans <| (segR (by decide) r_55115_55144).trans <| (segR (by decide) r_55144_55175).trans <| (segR (by decide) r_55175_55206).trans <| (segR (by decide) r_55206_55235).trans <| (segR (by decide) r_55235_55265).trans <| (segR (by decide) r_55265_55293).trans <| (segR (by decide) r_55293_55323).trans <| (segR (by decide) r_55323_55356).trans <| (segR (by decide) r_55356_55383).trans <| (segR (by decide) r_55383_55415).trans <| (segR (by decide) r_55415_55445).trans <| (segR (by decide) r_55445_55474).trans <| (segR (by decide) r_55474_55505).trans <| (segR (by decide) r_55505_55534).trans <| (segR (by decide) r_55534_55566).trans <| (segR (by decide) r_55566_55595).trans <| (segR (by decide) r_55595_55624).trans <| (segR (by decide) r_55624_55654).trans <| (segR (by decide) r_55654_55683).trans <| segR (by decide) r_55683_55713

end PackLean.D44.Dodindod.KC
