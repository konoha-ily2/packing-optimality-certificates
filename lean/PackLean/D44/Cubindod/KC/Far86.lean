-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f86 of the far segments 86 (v1.0.0 KR/Far86.lean), from the parts KR/Far86_q*.lean.
import PackLean.D44.Cubindod.KR.Far86_q0
import PackLean.D44.Cubindod.KR.Far86_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 77947 から歩 78842 まで（区間 30 本をつないだもの）。 -/
theorem f86 : (toks.drop 77947).foldl (wstepR P sbR) s_77947 = (toks.drop 78842).foldl (wstepR P sbR) s_78842 :=
  (segR (by decide) r_77947_77978).trans <| (segR (by decide) r_77978_78007).trans <| (segR (by decide) r_78007_78035).trans <| (segR (by decide) r_78035_78063).trans <| (segR (by decide) r_78063_78097).trans <| (segR (by decide) r_78097_78126).trans <| (segR (by decide) r_78126_78156).trans <| (segR (by decide) r_78156_78186).trans <| (segR (by decide) r_78186_78216).trans <| (segR (by decide) r_78216_78243).trans <| (segR (by decide) r_78243_78279).trans <| (segR (by decide) r_78279_78306).trans <| (segR (by decide) r_78306_78338).trans <| (segR (by decide) r_78338_78365).trans <| (segR (by decide) r_78365_78398).trans <| (segR (by decide) r_78398_78425).trans <| (segR (by decide) r_78425_78453).trans <| (segR (by decide) r_78453_78483).trans <| (segR (by decide) r_78483_78514).trans <| (segR (by decide) r_78514_78542).trans <| (segR (by decide) r_78542_78574).trans <| (segR (by decide) r_78574_78601).trans <| (segR (by decide) r_78601_78639).trans <| (segR (by decide) r_78639_78665).trans <| (segR (by decide) r_78665_78695).trans <| (segR (by decide) r_78695_78724).trans <| (segR (by decide) r_78724_78756).trans <| (segR (by decide) r_78756_78786).trans <| (segR (by decide) r_78786_78812).trans <| segR (by decide) r_78812_78842

end PackLean.D44.Cubindod.KC
