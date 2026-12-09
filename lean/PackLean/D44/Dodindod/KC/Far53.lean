-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f53 of the far segments 53 (v1.0.0 KR/Far53.lean), from the parts KR/Far53_q*.lean.
import PackLean.D44.Dodindod.KR.Far53_q0
import PackLean.D44.Dodindod.KR.Far53_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 50044 から歩 51091 まで（区間 30 本をつないだもの）。 -/
theorem f53 : (toks.drop 50044).foldl (wstepR P sbR) s_50044 = (toks.drop 51091).foldl (wstepR P sbR) s_51091 :=
  (segR (by decide) r_50044_50082).trans <| (segR (by decide) r_50082_50128).trans <| (segR (by decide) r_50128_50197).trans <| (segR (by decide) r_50197_50252).trans <| (segR (by decide) r_50252_50295).trans <| (segR (by decide) r_50295_50337).trans <| (segR (by decide) r_50337_50365).trans <| (segR (by decide) r_50365_50394).trans <| (segR (by decide) r_50394_50428).trans <| (segR (by decide) r_50428_50468).trans <| (segR (by decide) r_50468_50498).trans <| (segR (by decide) r_50498_50527).trans <| (segR (by decide) r_50527_50576).trans <| (segR (by decide) r_50576_50604).trans <| (segR (by decide) r_50604_50635).trans <| (segR (by decide) r_50635_50664).trans <| (segR (by decide) r_50664_50695).trans <| (segR (by decide) r_50695_50724).trans <| (segR (by decide) r_50724_50754).trans <| (segR (by decide) r_50754_50789).trans <| (segR (by decide) r_50789_50822).trans <| (segR (by decide) r_50822_50851).trans <| (segR (by decide) r_50851_50879).trans <| (segR (by decide) r_50879_50909).trans <| (segR (by decide) r_50909_50940).trans <| (segR (by decide) r_50940_50971).trans <| (segR (by decide) r_50971_50999).trans <| (segR (by decide) r_50999_51030).trans <| (segR (by decide) r_51030_51059).trans <| segR (by decide) r_51059_51091

end PackLean.D44.Dodindod.KC
