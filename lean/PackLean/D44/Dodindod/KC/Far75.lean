-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f75 of the far segments 75 (v1.0.0 KR/Far75.lean), from the parts KR/Far75_q*.lean.
import PackLean.D44.Dodindod.KR.Far75_q0
import PackLean.D44.Dodindod.KR.Far75_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 70232 から歩 71131 まで（区間 30 本をつないだもの）。 -/
theorem f75 : (toks.drop 70232).foldl (wstepR P sbR) s_70232 = (toks.drop 71131).foldl (wstepR P sbR) s_71131 :=
  (segR (by decide) r_70232_70263).trans <| (segR (by decide) r_70263_70292).trans <| (segR (by decide) r_70292_70321).trans <| (segR (by decide) r_70321_70351).trans <| (segR (by decide) r_70351_70382).trans <| (segR (by decide) r_70382_70410).trans <| (segR (by decide) r_70410_70440).trans <| (segR (by decide) r_70440_70470).trans <| (segR (by decide) r_70470_70501).trans <| (segR (by decide) r_70501_70531).trans <| (segR (by decide) r_70531_70561).trans <| (segR (by decide) r_70561_70593).trans <| (segR (by decide) r_70593_70622).trans <| (segR (by decide) r_70622_70654).trans <| (segR (by decide) r_70654_70680).trans <| (segR (by decide) r_70680_70711).trans <| (segR (by decide) r_70711_70743).trans <| (segR (by decide) r_70743_70774).trans <| (segR (by decide) r_70774_70803).trans <| (segR (by decide) r_70803_70831).trans <| (segR (by decide) r_70831_70860).trans <| (segR (by decide) r_70860_70893).trans <| (segR (by decide) r_70893_70920).trans <| (segR (by decide) r_70920_70951).trans <| (segR (by decide) r_70951_70980).trans <| (segR (by decide) r_70980_71012).trans <| (segR (by decide) r_71012_71039).trans <| (segR (by decide) r_71039_71071).trans <| (segR (by decide) r_71071_71101).trans <| segR (by decide) r_71101_71131

end PackLean.D44.Dodindod.KC
