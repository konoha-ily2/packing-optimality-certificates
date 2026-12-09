-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f32 of the far segments 32 (v1.0.0 KR/Far32.lean), from the parts KR/Far32_q*.lean.
import PackLean.D44.Cubindod.KR.Far32_q0
import PackLean.D44.Cubindod.KR.Far32_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 29069 から歩 29973 まで（区間 30 本をつないだもの）。 -/
theorem f32 : (toks.drop 29069).foldl (wstepR P sbR) s_29069 = (toks.drop 29973).foldl (wstepR P sbR) s_29973 :=
  (segR (by decide) r_29069_29102).trans <| (segR (by decide) r_29102_29131).trans <| (segR (by decide) r_29131_29163).trans <| (segR (by decide) r_29163_29192).trans <| (segR (by decide) r_29192_29221).trans <| (segR (by decide) r_29221_29251).trans <| (segR (by decide) r_29251_29280).trans <| (segR (by decide) r_29280_29317).trans <| (segR (by decide) r_29317_29343).trans <| (segR (by decide) r_29343_29371).trans <| (segR (by decide) r_29371_29401).trans <| (segR (by decide) r_29401_29435).trans <| (segR (by decide) r_29435_29463).trans <| (segR (by decide) r_29463_29494).trans <| (segR (by decide) r_29494_29522).trans <| (segR (by decide) r_29522_29554).trans <| (segR (by decide) r_29554_29582).trans <| (segR (by decide) r_29582_29613).trans <| (segR (by decide) r_29613_29642).trans <| (segR (by decide) r_29642_29672).trans <| (segR (by decide) r_29672_29702).trans <| (segR (by decide) r_29702_29731).trans <| (segR (by decide) r_29731_29763).trans <| (segR (by decide) r_29763_29796).trans <| (segR (by decide) r_29796_29823).trans <| (segR (by decide) r_29823_29852).trans <| (segR (by decide) r_29852_29886).trans <| (segR (by decide) r_29886_29915).trans <| (segR (by decide) r_29915_29943).trans <| segR (by decide) r_29943_29973

end PackLean.D44.Cubindod.KC
