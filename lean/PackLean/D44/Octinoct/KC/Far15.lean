-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f15 of the far segments 15 (v1.0.0 KR/Far15.lean), from the parts KR/Far15_q*.lean.
import PackLean.D44.Octinoct.KR.Far15_q0
import PackLean.D44.Octinoct.KR.Far15_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 13946 から歩 14849 まで（区間 30 本をつないだもの）。 -/
theorem f15 : (toks.drop 13946).foldl (wstepR P sbR) s_13946 = (toks.drop 14849).foldl (wstepR P sbR) s_14849 :=
  (segR (by decide) r_13946_13977).trans <| (segR (by decide) r_13977_14006).trans <| (segR (by decide) r_14006_14037).trans <| (segR (by decide) r_14037_14066).trans <| (segR (by decide) r_14066_14098).trans <| (segR (by decide) r_14098_14128).trans <| (segR (by decide) r_14128_14157).trans <| (segR (by decide) r_14157_14185).trans <| (segR (by decide) r_14185_14218).trans <| (segR (by decide) r_14218_14247).trans <| (segR (by decide) r_14247_14277).trans <| (segR (by decide) r_14277_14306).trans <| (segR (by decide) r_14306_14336).trans <| (segR (by decide) r_14336_14367).trans <| (segR (by decide) r_14367_14395).trans <| (segR (by decide) r_14395_14427).trans <| (segR (by decide) r_14427_14457).trans <| (segR (by decide) r_14457_14483).trans <| (segR (by decide) r_14483_14514).trans <| (segR (by decide) r_14514_14548).trans <| (segR (by decide) r_14548_14576).trans <| (segR (by decide) r_14576_14607).trans <| (segR (by decide) r_14607_14638).trans <| (segR (by decide) r_14638_14667).trans <| (segR (by decide) r_14667_14697).trans <| (segR (by decide) r_14697_14729).trans <| (segR (by decide) r_14729_14760).trans <| (segR (by decide) r_14760_14790).trans <| (segR (by decide) r_14790_14820).trans <| segR (by decide) r_14820_14849

end PackLean.D44.Octinoct.KC
