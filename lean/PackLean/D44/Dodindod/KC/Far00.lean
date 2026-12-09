-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f00 of the far segments 00 (v1.0.0 KR/Far00.lean), from the parts KR/Far00_q*.lean.
import PackLean.D44.Dodindod.KR.Far00_q0
import PackLean.D44.Dodindod.KR.Far00_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 0 から歩 1172 まで（区間 30 本をつないだもの）。 -/
theorem f00 : (toks.drop 0).foldl (wstepR P sbR) s_0 = (toks.drop 1172).foldl (wstepR P sbR) s_1172 :=
  (segR (by decide) r_0_91).trans <| (segR (by decide) r_91_131).trans <| (segR (by decide) r_131_181).trans <| (segR (by decide) r_181_219).trans <| (segR (by decide) r_219_264).trans <| (segR (by decide) r_264_305).trans <| (segR (by decide) r_305_336).trans <| (segR (by decide) r_336_366).trans <| (segR (by decide) r_366_398).trans <| (segR (by decide) r_398_428).trans <| (segR (by decide) r_428_458).trans <| (segR (by decide) r_458_491).trans <| (segR (by decide) r_491_526).trans <| (segR (by decide) r_526_555).trans <| (segR (by decide) r_555_583).trans <| (segR (by decide) r_583_615).trans <| (segR (by decide) r_615_687).trans <| (segR (by decide) r_687_720).trans <| (segR (by decide) r_720_763).trans <| (segR (by decide) r_763_797).trans <| (segR (by decide) r_797_833).trans <| (segR (by decide) r_833_863).trans <| (segR (by decide) r_863_900).trans <| (segR (by decide) r_900_929).trans <| (segR (by decide) r_929_960).trans <| (segR (by decide) r_960_1001).trans <| (segR (by decide) r_1001_1042).trans <| (segR (by decide) r_1042_1087).trans <| (segR (by decide) r_1087_1124).trans <| segR (by decide) r_1124_1172

end PackLean.D44.Dodindod.KC
