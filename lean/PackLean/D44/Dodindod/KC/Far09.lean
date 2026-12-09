-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f09 of the far segments 09 (v1.0.0 KR/Far09.lean), from the parts KR/Far09_q*.lean.
import PackLean.D44.Dodindod.KR.Far09_q0
import PackLean.D44.Dodindod.KR.Far09_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 8606 から歩 9507 まで（区間 30 本をつないだもの）。 -/
theorem f09 : (toks.drop 8606).foldl (wstepR P sbR) s_8606 = (toks.drop 9507).foldl (wstepR P sbR) s_9507 :=
  (segR (by decide) r_8606_8638).trans <| (segR (by decide) r_8638_8666).trans <| (segR (by decide) r_8666_8697).trans <| (segR (by decide) r_8697_8725).trans <| (segR (by decide) r_8725_8754).trans <| (segR (by decide) r_8754_8788).trans <| (segR (by decide) r_8788_8816).trans <| (segR (by decide) r_8816_8845).trans <| (segR (by decide) r_8845_8876).trans <| (segR (by decide) r_8876_8904).trans <| (segR (by decide) r_8904_8936).trans <| (segR (by decide) r_8936_8968).trans <| (segR (by decide) r_8968_8996).trans <| (segR (by decide) r_8996_9027).trans <| (segR (by decide) r_9027_9055).trans <| (segR (by decide) r_9055_9088).trans <| (segR (by decide) r_9088_9115).trans <| (segR (by decide) r_9115_9144).trans <| (segR (by decide) r_9144_9177).trans <| (segR (by decide) r_9177_9203).trans <| (segR (by decide) r_9203_9236).trans <| (segR (by decide) r_9236_9268).trans <| (segR (by decide) r_9268_9297).trans <| (segR (by decide) r_9297_9326).trans <| (segR (by decide) r_9326_9359).trans <| (segR (by decide) r_9359_9384).trans <| (segR (by decide) r_9384_9417).trans <| (segR (by decide) r_9417_9446).trans <| (segR (by decide) r_9446_9480).trans <| segR (by decide) r_9480_9507

end PackLean.D44.Dodindod.KC
