-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f64 of the far segments 64 (v1.0.0 KR/Far64.lean), from the parts KR/Far64_q*.lean.
import PackLean.D44.Dodindod.KR.Far64_q0
import PackLean.D44.Dodindod.KR.Far64_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 60328 から歩 61230 まで（区間 30 本をつないだもの）。 -/
theorem f64 : (toks.drop 60328).foldl (wstepR P sbR) s_60328 = (toks.drop 61230).foldl (wstepR P sbR) s_61230 :=
  (segR (by decide) r_60328_60361).trans <| (segR (by decide) r_60361_60388).trans <| (segR (by decide) r_60388_60419).trans <| (segR (by decide) r_60419_60450).trans <| (segR (by decide) r_60450_60479).trans <| (segR (by decide) r_60479_60507).trans <| (segR (by decide) r_60507_60538).trans <| (segR (by decide) r_60538_60568).trans <| (segR (by decide) r_60568_60599).trans <| (segR (by decide) r_60599_60629).trans <| (segR (by decide) r_60629_60659).trans <| (segR (by decide) r_60659_60689).trans <| (segR (by decide) r_60689_60718).trans <| (segR (by decide) r_60718_60747).trans <| (segR (by decide) r_60747_60778).trans <| (segR (by decide) r_60778_60808).trans <| (segR (by decide) r_60808_60841).trans <| (segR (by decide) r_60841_60871).trans <| (segR (by decide) r_60871_60900).trans <| (segR (by decide) r_60900_60932).trans <| (segR (by decide) r_60932_60960).trans <| (segR (by decide) r_60960_60990).trans <| (segR (by decide) r_60990_61019).trans <| (segR (by decide) r_61019_61050).trans <| (segR (by decide) r_61050_61081).trans <| (segR (by decide) r_61081_61109).trans <| (segR (by decide) r_61109_61141).trans <| (segR (by decide) r_61141_61169).trans <| (segR (by decide) r_61169_61200).trans <| segR (by decide) r_61200_61230

end PackLean.D44.Dodindod.KC
