-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f67 of the far segments 67 (v1.0.0 KR/Far67.lean), from the parts KR/Far67_q*.lean.
import PackLean.D44.Cubindod.KR.Far67_q0
import PackLean.D44.Cubindod.KR.Far67_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 60871 から歩 61771 まで（区間 30 本をつないだもの）。 -/
theorem f67 : (toks.drop 60871).foldl (wstepR P sbR) s_60871 = (toks.drop 61771).foldl (wstepR P sbR) s_61771 :=
  (segR (by decide) r_60871_60906).trans <| (segR (by decide) r_60906_60936).trans <| (segR (by decide) r_60936_60963).trans <| (segR (by decide) r_60963_60994).trans <| (segR (by decide) r_60994_61023).trans <| (segR (by decide) r_61023_61052).trans <| (segR (by decide) r_61052_61086).trans <| (segR (by decide) r_61086_61112).trans <| (segR (by decide) r_61112_61142).trans <| (segR (by decide) r_61142_61174).trans <| (segR (by decide) r_61174_61207).trans <| (segR (by decide) r_61207_61233).trans <| (segR (by decide) r_61233_61262).trans <| (segR (by decide) r_61262_61296).trans <| (segR (by decide) r_61296_61323).trans <| (segR (by decide) r_61323_61350).trans <| (segR (by decide) r_61350_61380).trans <| (segR (by decide) r_61380_61412).trans <| (segR (by decide) r_61412_61444).trans <| (segR (by decide) r_61444_61470).trans <| (segR (by decide) r_61470_61504).trans <| (segR (by decide) r_61504_61536).trans <| (segR (by decide) r_61536_61563).trans <| (segR (by decide) r_61563_61595).trans <| (segR (by decide) r_61595_61625).trans <| (segR (by decide) r_61625_61651).trans <| (segR (by decide) r_61651_61683).trans <| (segR (by decide) r_61683_61713).trans <| (segR (by decide) r_61713_61743).trans <| segR (by decide) r_61743_61771

end PackLean.D44.Cubindod.KC
