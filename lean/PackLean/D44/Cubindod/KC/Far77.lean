-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f77 of the far segments 77 (v1.0.0 KR/Far77.lean), from the parts KR/Far77_q*.lean.
import PackLean.D44.Cubindod.KR.Far77_q0
import PackLean.D44.Cubindod.KR.Far77_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 69858 から歩 70760 まで（区間 30 本をつないだもの）。 -/
theorem f77 : (toks.drop 69858).foldl (wstepR P sbR) s_69858 = (toks.drop 70760).foldl (wstepR P sbR) s_70760 :=
  (segR (by decide) r_69858_69891).trans <| (segR (by decide) r_69891_69918).trans <| (segR (by decide) r_69918_69943).trans <| (segR (by decide) r_69943_69974).trans <| (segR (by decide) r_69974_70008).trans <| (segR (by decide) r_70008_70041).trans <| (segR (by decide) r_70041_70070).trans <| (segR (by decide) r_70070_70099).trans <| (segR (by decide) r_70099_70131).trans <| (segR (by decide) r_70131_70161).trans <| (segR (by decide) r_70161_70187).trans <| (segR (by decide) r_70187_70216).trans <| (segR (by decide) r_70216_70248).trans <| (segR (by decide) r_70248_70281).trans <| (segR (by decide) r_70281_70307).trans <| (segR (by decide) r_70307_70335).trans <| (segR (by decide) r_70335_70366).trans <| (segR (by decide) r_70366_70398).trans <| (segR (by decide) r_70398_70424).trans <| (segR (by decide) r_70424_70458).trans <| (segR (by decide) r_70458_70487).trans <| (segR (by decide) r_70487_70515).trans <| (segR (by decide) r_70515_70544).trans <| (segR (by decide) r_70544_70578).trans <| (segR (by decide) r_70578_70609).trans <| (segR (by decide) r_70609_70637).trans <| (segR (by decide) r_70637_70668).trans <| (segR (by decide) r_70668_70702).trans <| (segR (by decide) r_70702_70727).trans <| segR (by decide) r_70727_70760

end PackLean.D44.Cubindod.KC
