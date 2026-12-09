-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f87 of the far segments 87 (v1.0.0 KR/Far87.lean), from the parts KR/Far87_q*.lean.
import PackLean.D44.Cubindod.KR.Far87_q0
import PackLean.D44.Cubindod.KR.Far87_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 78842 から歩 79744 まで（区間 30 本をつないだもの）。 -/
theorem f87 : (toks.drop 78842).foldl (wstepR P sbR) s_78842 = (toks.drop 79744).foldl (wstepR P sbR) s_79744 :=
  (segR (by decide) r_78842_78873).trans <| (segR (by decide) r_78873_78907).trans <| (segR (by decide) r_78907_78932).trans <| (segR (by decide) r_78932_78966).trans <| (segR (by decide) r_78966_78992).trans <| (segR (by decide) r_78992_79023).trans <| (segR (by decide) r_79023_79049).trans <| (segR (by decide) r_79049_79083).trans <| (segR (by decide) r_79083_79113).trans <| (segR (by decide) r_79113_79141).trans <| (segR (by decide) r_79141_79170).trans <| (segR (by decide) r_79170_79204).trans <| (segR (by decide) r_79204_79235).trans <| (segR (by decide) r_79235_79263).trans <| (segR (by decide) r_79263_79294).trans <| (segR (by decide) r_79294_79324).trans <| (segR (by decide) r_79324_79353).trans <| (segR (by decide) r_79353_79387).trans <| (segR (by decide) r_79387_79412).trans <| (segR (by decide) r_79412_79443).trans <| (segR (by decide) r_79443_79474).trans <| (segR (by decide) r_79474_79504).trans <| (segR (by decide) r_79504_79534).trans <| (segR (by decide) r_79534_79561).trans <| (segR (by decide) r_79561_79594).trans <| (segR (by decide) r_79594_79623).trans <| (segR (by decide) r_79623_79653).trans <| (segR (by decide) r_79653_79683).trans <| (segR (by decide) r_79683_79709).trans <| segR (by decide) r_79709_79744

end PackLean.D44.Cubindod.KC
