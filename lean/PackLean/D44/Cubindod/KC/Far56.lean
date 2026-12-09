-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f56 of the far segments 56 (v1.0.0 KR/Far56.lean), from the parts KR/Far56_q*.lean.
import PackLean.D44.Cubindod.KR.Far56_q0
import PackLean.D44.Cubindod.KR.Far56_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 50953 から歩 51853 まで（区間 30 本をつないだもの）。 -/
theorem f56 : (toks.drop 50953).foldl (wstepR P sbR) s_50953 = (toks.drop 51853).foldl (wstepR P sbR) s_51853 :=
  (segR (by decide) r_50953_50982).trans <| (segR (by decide) r_50982_51013).trans <| (segR (by decide) r_51013_51041).trans <| (segR (by decide) r_51041_51069).trans <| (segR (by decide) r_51069_51099).trans <| (segR (by decide) r_51099_51130).trans <| (segR (by decide) r_51130_51163).trans <| (segR (by decide) r_51163_51192).trans <| (segR (by decide) r_51192_51221).trans <| (segR (by decide) r_51221_51252).trans <| (segR (by decide) r_51252_51284).trans <| (segR (by decide) r_51284_51312).trans <| (segR (by decide) r_51312_51341).trans <| (segR (by decide) r_51341_51370).trans <| (segR (by decide) r_51370_51404).trans <| (segR (by decide) r_51404_51432).trans <| (segR (by decide) r_51432_51464).trans <| (segR (by decide) r_51464_51493).trans <| (segR (by decide) r_51493_51527).trans <| (segR (by decide) r_51527_51553).trans <| (segR (by decide) r_51553_51585).trans <| (segR (by decide) r_51585_51613).trans <| (segR (by decide) r_51613_51643).trans <| (segR (by decide) r_51643_51676).trans <| (segR (by decide) r_51676_51702).trans <| (segR (by decide) r_51702_51733).trans <| (segR (by decide) r_51733_51765).trans <| (segR (by decide) r_51765_51794).trans <| (segR (by decide) r_51794_51825).trans <| segR (by decide) r_51825_51853

end PackLean.D44.Cubindod.KC
