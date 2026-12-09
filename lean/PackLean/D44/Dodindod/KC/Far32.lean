-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f32 of the far segments 32 (v1.0.0 KR/Far32.lean), from the parts KR/Far32_q*.lean.
import PackLean.D44.Dodindod.KR.Far32_q0
import PackLean.D44.Dodindod.KR.Far32_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 30072 から歩 31025 まで（区間 30 本をつないだもの）。 -/
theorem f32 : (toks.drop 30072).foldl (wstepR P sbR) s_30072 = (toks.drop 31025).foldl (wstepR P sbR) s_31025 :=
  (segR (by decide) r_30072_30103).trans <| (segR (by decide) r_30103_30131).trans <| (segR (by decide) r_30131_30162).trans <| (segR (by decide) r_30162_30193).trans <| (segR (by decide) r_30193_30221).trans <| (segR (by decide) r_30221_30251).trans <| (segR (by decide) r_30251_30284).trans <| (segR (by decide) r_30284_30310).trans <| (segR (by decide) r_30310_30339).trans <| (segR (by decide) r_30339_30368).trans <| (segR (by decide) r_30368_30402).trans <| (segR (by decide) r_30402_30431).trans <| (segR (by decide) r_30431_30461).trans <| (segR (by decide) r_30461_30491).trans <| (segR (by decide) r_30491_30518).trans <| (segR (by decide) r_30518_30551).trans <| (segR (by decide) r_30551_30580).trans <| (segR (by decide) r_30580_30610).trans <| (segR (by decide) r_30610_30639).trans <| (segR (by decide) r_30639_30668).trans <| (segR (by decide) r_30668_30708).trans <| (segR (by decide) r_30708_30739).trans <| (segR (by decide) r_30739_30777).trans <| (segR (by decide) r_30777_30811).trans <| (segR (by decide) r_30811_30843).trans <| (segR (by decide) r_30843_30888).trans <| (segR (by decide) r_30888_30927).trans <| (segR (by decide) r_30927_30956).trans <| (segR (by decide) r_30956_30990).trans <| segR (by decide) r_30990_31025

end PackLean.D44.Dodindod.KC
