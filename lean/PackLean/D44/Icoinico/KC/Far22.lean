-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f22 of the far segments 22 (v1.0.0 KR/Far22.lean), from the parts KR/Far22_q*.lean.
import PackLean.D44.Icoinico.KR.Far22_q0
import PackLean.D44.Icoinico.KR.Far22_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 20005 から歩 20906 まで（区間 30 本をつないだもの）。 -/
theorem f22 : (toks.drop 20005).foldl (wstepR P sbR) s_20005 = (toks.drop 20906).foldl (wstepR P sbR) s_20906 :=
  (segR (by decide) r_20005_20040).trans <| (segR (by decide) r_20040_20072).trans <| (segR (by decide) r_20072_20099).trans <| (segR (by decide) r_20099_20132).trans <| (segR (by decide) r_20132_20160).trans <| (segR (by decide) r_20160_20188).trans <| (segR (by decide) r_20188_20220).trans <| (segR (by decide) r_20220_20250).trans <| (segR (by decide) r_20250_20280).trans <| (segR (by decide) r_20280_20306).trans <| (segR (by decide) r_20306_20340).trans <| (segR (by decide) r_20340_20367).trans <| (segR (by decide) r_20367_20398).trans <| (segR (by decide) r_20398_20427).trans <| (segR (by decide) r_20427_20461).trans <| (segR (by decide) r_20461_20489).trans <| (segR (by decide) r_20489_20521).trans <| (segR (by decide) r_20521_20548).trans <| (segR (by decide) r_20548_20578).trans <| (segR (by decide) r_20578_20608).trans <| (segR (by decide) r_20608_20640).trans <| (segR (by decide) r_20640_20667).trans <| (segR (by decide) r_20667_20695).trans <| (segR (by decide) r_20695_20729).trans <| (segR (by decide) r_20729_20757).trans <| (segR (by decide) r_20757_20784).trans <| (segR (by decide) r_20784_20817).trans <| (segR (by decide) r_20817_20845).trans <| (segR (by decide) r_20845_20877).trans <| segR (by decide) r_20877_20906

end PackLean.D44.Icoinico.KC
