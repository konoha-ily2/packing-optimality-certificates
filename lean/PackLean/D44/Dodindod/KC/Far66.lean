-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f66 of the far segments 66 (v1.0.0 KR/Far66.lean), from the parts KR/Far66_q*.lean.
import PackLean.D44.Dodindod.KR.Far66_q0
import PackLean.D44.Dodindod.KR.Far66_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 62131 から歩 63032 まで（区間 30 本をつないだもの）。 -/
theorem f66 : (toks.drop 62131).foldl (wstepR P sbR) s_62131 = (toks.drop 63032).foldl (wstepR P sbR) s_63032 :=
  (segR (by decide) r_62131_62161).trans <| (segR (by decide) r_62161_62192).trans <| (segR (by decide) r_62192_62220).trans <| (segR (by decide) r_62220_62249).trans <| (segR (by decide) r_62249_62279).trans <| (segR (by decide) r_62279_62311).trans <| (segR (by decide) r_62311_62342).trans <| (segR (by decide) r_62342_62371).trans <| (segR (by decide) r_62371_62401).trans <| (segR (by decide) r_62401_62430).trans <| (segR (by decide) r_62430_62463).trans <| (segR (by decide) r_62463_62492).trans <| (segR (by decide) r_62492_62522).trans <| (segR (by decide) r_62522_62554).trans <| (segR (by decide) r_62554_62582).trans <| (segR (by decide) r_62582_62612).trans <| (segR (by decide) r_62612_62640).trans <| (segR (by decide) r_62640_62671).trans <| (segR (by decide) r_62671_62701).trans <| (segR (by decide) r_62701_62732).trans <| (segR (by decide) r_62732_62763).trans <| (segR (by decide) r_62763_62790).trans <| (segR (by decide) r_62790_62823).trans <| (segR (by decide) r_62823_62849).trans <| (segR (by decide) r_62849_62883).trans <| (segR (by decide) r_62883_62912).trans <| (segR (by decide) r_62912_62942).trans <| (segR (by decide) r_62942_62971).trans <| (segR (by decide) r_62971_63000).trans <| segR (by decide) r_63000_63032

end PackLean.D44.Dodindod.KC
