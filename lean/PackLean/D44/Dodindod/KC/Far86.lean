-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f86 of the far segments 86 (v1.0.0 KR/Far86.lean), from the parts KR/Far86_q*.lean.
import PackLean.D44.Dodindod.KR.Far86_q0
import PackLean.D44.Dodindod.KR.Far86_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 80254 から歩 81205 まで（区間 30 本をつないだもの）。 -/
theorem f86 : (toks.drop 80254).foldl (wstepR P sbR) s_80254 = (toks.drop 81205).foldl (wstepR P sbR) s_81205 :=
  (segR (by decide) r_80254_80282).trans <| (segR (by decide) r_80282_80311).trans <| (segR (by decide) r_80311_80344).trans <| (segR (by decide) r_80344_80372).trans <| (segR (by decide) r_80372_80401).trans <| (segR (by decide) r_80401_80430).trans <| (segR (by decide) r_80430_80461).trans <| (segR (by decide) r_80461_80492).trans <| (segR (by decide) r_80492_80520).trans <| (segR (by decide) r_80520_80551).trans <| (segR (by decide) r_80551_80578).trans <| (segR (by decide) r_80578_80610).trans <| (segR (by decide) r_80610_80637).trans <| (segR (by decide) r_80637_80667).trans <| (segR (by decide) r_80667_80699).trans <| (segR (by decide) r_80699_80729).trans <| (segR (by decide) r_80729_80757).trans <| (segR (by decide) r_80757_80788).trans <| (segR (by decide) r_80788_80818).trans <| (segR (by decide) r_80818_80846).trans <| (segR (by decide) r_80846_80885).trans <| (segR (by decide) r_80885_80927).trans <| (segR (by decide) r_80927_80959).trans <| (segR (by decide) r_80959_81000).trans <| (segR (by decide) r_81000_81033).trans <| (segR (by decide) r_81033_81062).trans <| (segR (by decide) r_81062_81098).trans <| (segR (by decide) r_81098_81131).trans <| (segR (by decide) r_81131_81173).trans <| segR (by decide) r_81173_81205

end PackLean.D44.Dodindod.KC
