-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f73 of the far segments 73 (v1.0.0 KR/Far73.lean), from the parts KR/Far73_q*.lean.
import PackLean.D44.Dodindod.KR.Far73_q0
import PackLean.D44.Dodindod.KR.Far73_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 68429 から歩 69326 まで（区間 30 本をつないだもの）。 -/
theorem f73 : (toks.drop 68429).foldl (wstepR P sbR) s_68429 = (toks.drop 69326).foldl (wstepR P sbR) s_69326 :=
  (segR (by decide) r_68429_68461).trans <| (segR (by decide) r_68461_68489).trans <| (segR (by decide) r_68489_68520).trans <| (segR (by decide) r_68520_68550).trans <| (segR (by decide) r_68550_68578).trans <| (segR (by decide) r_68578_68610).trans <| (segR (by decide) r_68610_68639).trans <| (segR (by decide) r_68639_68672).trans <| (segR (by decide) r_68672_68700).trans <| (segR (by decide) r_68700_68731).trans <| (segR (by decide) r_68731_68761).trans <| (segR (by decide) r_68761_68791).trans <| (segR (by decide) r_68791_68821).trans <| (segR (by decide) r_68821_68848).trans <| (segR (by decide) r_68848_68879).trans <| (segR (by decide) r_68879_68913).trans <| (segR (by decide) r_68913_68939).trans <| (segR (by decide) r_68939_68968).trans <| (segR (by decide) r_68968_68996).trans <| (segR (by decide) r_68996_69031).trans <| (segR (by decide) r_69031_69061).trans <| (segR (by decide) r_69061_69092).trans <| (segR (by decide) r_69092_69123).trans <| (segR (by decide) r_69123_69150).trans <| (segR (by decide) r_69150_69180).trans <| (segR (by decide) r_69180_69211).trans <| (segR (by decide) r_69211_69241).trans <| (segR (by decide) r_69241_69271).trans <| (segR (by decide) r_69271_69300).trans <| segR (by decide) r_69300_69326

end PackLean.D44.Dodindod.KC
