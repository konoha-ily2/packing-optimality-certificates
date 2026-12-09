-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f33 of the far segments 33 (v1.0.0 KR/Far33.lean), from the parts KR/Far33_q*.lean.
import PackLean.D44.Icoinico.KR.Far33_q0
import PackLean.D44.Icoinico.KR.Far33_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 29906 から歩 30806 まで（区間 30 本をつないだもの）。 -/
theorem f33 : (toks.drop 29906).foldl (wstepR P sbR) s_29906 = (toks.drop 30806).foldl (wstepR P sbR) s_30806 :=
  (segR (by decide) r_29906_29935).trans <| (segR (by decide) r_29935_29964).trans <| (segR (by decide) r_29964_29994).trans <| (segR (by decide) r_29994_30023).trans <| (segR (by decide) r_30023_30052).trans <| (segR (by decide) r_30052_30086).trans <| (segR (by decide) r_30086_30114).trans <| (segR (by decide) r_30114_30143).trans <| (segR (by decide) r_30143_30172).trans <| (segR (by decide) r_30172_30204).trans <| (segR (by decide) r_30204_30234).trans <| (segR (by decide) r_30234_30265).trans <| (segR (by decide) r_30265_30295).trans <| (segR (by decide) r_30295_30325).trans <| (segR (by decide) r_30325_30354).trans <| (segR (by decide) r_30354_30386).trans <| (segR (by decide) r_30386_30414).trans <| (segR (by decide) r_30414_30444).trans <| (segR (by decide) r_30444_30473).trans <| (segR (by decide) r_30473_30503).trans <| (segR (by decide) r_30503_30532).trans <| (segR (by decide) r_30532_30566).trans <| (segR (by decide) r_30566_30597).trans <| (segR (by decide) r_30597_30624).trans <| (segR (by decide) r_30624_30657).trans <| (segR (by decide) r_30657_30685).trans <| (segR (by decide) r_30685_30718).trans <| (segR (by decide) r_30718_30744).trans <| (segR (by decide) r_30744_30774).trans <| segR (by decide) r_30774_30806

end PackLean.D44.Icoinico.KC
