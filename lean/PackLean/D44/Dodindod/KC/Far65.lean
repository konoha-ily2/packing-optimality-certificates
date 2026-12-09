-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f65 of the far segments 65 (v1.0.0 KR/Far65.lean), from the parts KR/Far65_q*.lean.
import PackLean.D44.Dodindod.KR.Far65_q0
import PackLean.D44.Dodindod.KR.Far65_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 61230 から歩 62131 まで（区間 30 本をつないだもの）。 -/
theorem f65 : (toks.drop 61230).foldl (wstepR P sbR) s_61230 = (toks.drop 62131).foldl (wstepR P sbR) s_62131 :=
  (segR (by decide) r_61230_61261).trans <| (segR (by decide) r_61261_61290).trans <| (segR (by decide) r_61290_61318).trans <| (segR (by decide) r_61318_61351).trans <| (segR (by decide) r_61351_61380).trans <| (segR (by decide) r_61380_61411).trans <| (segR (by decide) r_61411_61440).trans <| (segR (by decide) r_61440_61470).trans <| (segR (by decide) r_61470_61499).trans <| (segR (by decide) r_61499_61530).trans <| (segR (by decide) r_61530_61560).trans <| (segR (by decide) r_61560_61590).trans <| (segR (by decide) r_61590_61620).trans <| (segR (by decide) r_61620_61649).trans <| (segR (by decide) r_61649_61679).trans <| (segR (by decide) r_61679_61710).trans <| (segR (by decide) r_61710_61741).trans <| (segR (by decide) r_61741_61770).trans <| (segR (by decide) r_61770_61802).trans <| (segR (by decide) r_61802_61832).trans <| (segR (by decide) r_61832_61860).trans <| (segR (by decide) r_61860_61891).trans <| (segR (by decide) r_61891_61920).trans <| (segR (by decide) r_61920_61951).trans <| (segR (by decide) r_61951_61982).trans <| (segR (by decide) r_61982_62011).trans <| (segR (by decide) r_62011_62038).trans <| (segR (by decide) r_62038_62071).trans <| (segR (by decide) r_62071_62100).trans <| segR (by decide) r_62100_62131

end PackLean.D44.Dodindod.KC
