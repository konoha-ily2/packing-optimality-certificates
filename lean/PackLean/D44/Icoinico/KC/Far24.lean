-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f24 of the far segments 24 (v1.0.0 KR/Far24.lean), from the parts KR/Far24_q*.lean.
import PackLean.D44.Icoinico.KR.Far24_q0
import PackLean.D44.Icoinico.KR.Far24_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 21805 から歩 22704 まで（区間 30 本をつないだもの）。 -/
theorem f24 : (toks.drop 21805).foldl (wstepR P sbR) s_21805 = (toks.drop 22704).foldl (wstepR P sbR) s_22704 :=
  (segR (by decide) r_21805_21838).trans <| (segR (by decide) r_21838_21865).trans <| (segR (by decide) r_21865_21893).trans <| (segR (by decide) r_21893_21922).trans <| (segR (by decide) r_21922_21954).trans <| (segR (by decide) r_21954_21988).trans <| (segR (by decide) r_21988_22016).trans <| (segR (by decide) r_22016_22046).trans <| (segR (by decide) r_22046_22074).trans <| (segR (by decide) r_22074_22104).trans <| (segR (by decide) r_22104_22130).trans <| (segR (by decide) r_22130_22160).trans <| (segR (by decide) r_22160_22192).trans <| (segR (by decide) r_22192_22220).trans <| (segR (by decide) r_22220_22251).trans <| (segR (by decide) r_22251_22280).trans <| (segR (by decide) r_22280_22311).trans <| (segR (by decide) r_22311_22340).trans <| (segR (by decide) r_22340_22372).trans <| (segR (by decide) r_22372_22402).trans <| (segR (by decide) r_22402_22432).trans <| (segR (by decide) r_22432_22463).trans <| (segR (by decide) r_22463_22491).trans <| (segR (by decide) r_22491_22522).trans <| (segR (by decide) r_22522_22553).trans <| (segR (by decide) r_22553_22580).trans <| (segR (by decide) r_22580_22613).trans <| (segR (by decide) r_22613_22642).trans <| (segR (by decide) r_22642_22672).trans <| segR (by decide) r_22672_22704

end PackLean.D44.Icoinico.KC
