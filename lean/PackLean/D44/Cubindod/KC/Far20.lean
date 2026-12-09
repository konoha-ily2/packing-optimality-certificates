-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f20 of the far segments 20 (v1.0.0 KR/Far20.lean), from the parts KR/Far20_q*.lean.
import PackLean.D44.Cubindod.KR.Far20_q0
import PackLean.D44.Cubindod.KR.Far20_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 18172 から歩 19075 まで（区間 30 本をつないだもの）。 -/
theorem f20 : (toks.drop 18172).foldl (wstepR P sbR) s_18172 = (toks.drop 19075).foldl (wstepR P sbR) s_19075 :=
  (segR (by decide) r_18172_18201).trans <| (segR (by decide) r_18201_18230).trans <| (segR (by decide) r_18230_18262).trans <| (segR (by decide) r_18262_18287).trans <| (segR (by decide) r_18287_18321).trans <| (segR (by decide) r_18321_18347).trans <| (segR (by decide) r_18347_18381).trans <| (segR (by decide) r_18381_18412).trans <| (segR (by decide) r_18412_18444).trans <| (segR (by decide) r_18444_18474).trans <| (segR (by decide) r_18474_18506).trans <| (segR (by decide) r_18506_18534).trans <| (segR (by decide) r_18534_18562).trans <| (segR (by decide) r_18562_18594).trans <| (segR (by decide) r_18594_18624).trans <| (segR (by decide) r_18624_18654).trans <| (segR (by decide) r_18654_18683).trans <| (segR (by decide) r_18683_18711).trans <| (segR (by decide) r_18711_18744).trans <| (segR (by decide) r_18744_18769).trans <| (segR (by decide) r_18769_18803).trans <| (segR (by decide) r_18803_18829).trans <| (segR (by decide) r_18829_18863).trans <| (segR (by decide) r_18863_18893).trans <| (segR (by decide) r_18893_18925).trans <| (segR (by decide) r_18925_18952).trans <| (segR (by decide) r_18952_18988).trans <| (segR (by decide) r_18988_19014).trans <| (segR (by decide) r_19014_19043).trans <| segR (by decide) r_19043_19075

end PackLean.D44.Cubindod.KC
