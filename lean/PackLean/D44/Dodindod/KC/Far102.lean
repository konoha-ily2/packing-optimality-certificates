-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f102 of the far segments 102 (v1.0.0 KR/Far102.lean), from the parts KR/Far102_q*.lean.
import PackLean.D44.Dodindod.KR.Far102_q0
import PackLean.D44.Dodindod.KR.Far102_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 95534 から歩 96433 まで（区間 30 本をつないだもの）。 -/
theorem f102 : (toks.drop 95534).foldl (wstepR P sbR) s_95534 = (toks.drop 96433).foldl (wstepR P sbR) s_96433 :=
  (segR (by decide) r_95534_95564).trans <| (segR (by decide) r_95564_95595).trans <| (segR (by decide) r_95595_95624).trans <| (segR (by decide) r_95624_95652).trans <| (segR (by decide) r_95652_95682).trans <| (segR (by decide) r_95682_95711).trans <| (segR (by decide) r_95711_95742).trans <| (segR (by decide) r_95742_95772).trans <| (segR (by decide) r_95772_95802).trans <| (segR (by decide) r_95802_95833).trans <| (segR (by decide) r_95833_95862).trans <| (segR (by decide) r_95862_95892).trans <| (segR (by decide) r_95892_95921).trans <| (segR (by decide) r_95921_95952).trans <| (segR (by decide) r_95952_95980).trans <| (segR (by decide) r_95980_96012).trans <| (segR (by decide) r_96012_96043).trans <| (segR (by decide) r_96043_96072).trans <| (segR (by decide) r_96072_96100).trans <| (segR (by decide) r_96100_96133).trans <| (segR (by decide) r_96133_96161).trans <| (segR (by decide) r_96161_96189).trans <| (segR (by decide) r_96189_96220).trans <| (segR (by decide) r_96220_96250).trans <| (segR (by decide) r_96250_96282).trans <| (segR (by decide) r_96282_96312).trans <| (segR (by decide) r_96312_96343).trans <| (segR (by decide) r_96343_96370).trans <| (segR (by decide) r_96370_96401).trans <| segR (by decide) r_96401_96433

end PackLean.D44.Dodindod.KC
