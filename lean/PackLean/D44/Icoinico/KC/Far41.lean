-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f41 of the far segments 41 (v1.0.0 KR/Far41.lean), from the parts KR/Far41_q*.lean.
import PackLean.D44.Icoinico.KR.Far41_q0
import PackLean.D44.Icoinico.KR.Far41_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 37158 から歩 38078 まで（区間 30 本をつないだもの）。 -/
theorem f41 : (toks.drop 37158).foldl (wstepR P sbR) s_37158 = (toks.drop 38078).foldl (wstepR P sbR) s_38078 :=
  (segR (by decide) r_37158_37187).trans <| (segR (by decide) r_37187_37219).trans <| (segR (by decide) r_37219_37250).trans <| (segR (by decide) r_37250_37278).trans <| (segR (by decide) r_37278_37308).trans <| (segR (by decide) r_37308_37339).trans <| (segR (by decide) r_37339_37368).trans <| (segR (by decide) r_37368_37399).trans <| (segR (by decide) r_37399_37428).trans <| (segR (by decide) r_37428_37461).trans <| (segR (by decide) r_37461_37489).trans <| (segR (by decide) r_37489_37518).trans <| (segR (by decide) r_37518_37549).trans <| (segR (by decide) r_37549_37580).trans <| (segR (by decide) r_37580_37610).trans <| (segR (by decide) r_37610_37641).trans <| (segR (by decide) r_37641_37669).trans <| (segR (by decide) r_37669_37698).trans <| (segR (by decide) r_37698_37731).trans <| (segR (by decide) r_37731_37759).trans <| (segR (by decide) r_37759_37789).trans <| (segR (by decide) r_37789_37819).trans <| (segR (by decide) r_37819_37847).trans <| (segR (by decide) r_37847_37877).trans <| (segR (by decide) r_37877_37912).trans <| (segR (by decide) r_37912_37953).trans <| (segR (by decide) r_37953_37982).trans <| (segR (by decide) r_37982_38015).trans <| (segR (by decide) r_38015_38048).trans <| segR (by decide) r_38048_38078

end PackLean.D44.Icoinico.KC
