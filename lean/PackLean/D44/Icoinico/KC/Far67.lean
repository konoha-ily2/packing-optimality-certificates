-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f67 of the far segments 67 (v1.0.0 KR/Far67.lean), from the parts KR/Far67_q*.lean.
import PackLean.D44.Icoinico.KR.Far67_q0
import PackLean.D44.Icoinico.KR.Far67_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 61221 から歩 62123 まで（区間 30 本をつないだもの）。 -/
theorem f67 : (toks.drop 61221).foldl (wstepR P sbR) s_61221 = (toks.drop 62123).foldl (wstepR P sbR) s_62123 :=
  (segR (by decide) r_61221_61251).trans <| (segR (by decide) r_61251_61282).trans <| (segR (by decide) r_61282_61312).trans <| (segR (by decide) r_61312_61342).trans <| (segR (by decide) r_61342_61371).trans <| (segR (by decide) r_61371_61402).trans <| (segR (by decide) r_61402_61435).trans <| (segR (by decide) r_61435_61461).trans <| (segR (by decide) r_61461_61492).trans <| (segR (by decide) r_61492_61523).trans <| (segR (by decide) r_61523_61552).trans <| (segR (by decide) r_61552_61582).trans <| (segR (by decide) r_61582_61609).trans <| (segR (by decide) r_61609_61642).trans <| (segR (by decide) r_61642_61672).trans <| (segR (by decide) r_61672_61701).trans <| (segR (by decide) r_61701_61730).trans <| (segR (by decide) r_61730_61759).trans <| (segR (by decide) r_61759_61794).trans <| (segR (by decide) r_61794_61824).trans <| (segR (by decide) r_61824_61855).trans <| (segR (by decide) r_61855_61884).trans <| (segR (by decide) r_61884_61915).trans <| (segR (by decide) r_61915_61944).trans <| (segR (by decide) r_61944_61973).trans <| (segR (by decide) r_61973_62005).trans <| (segR (by decide) r_62005_62037).trans <| (segR (by decide) r_62037_62065).trans <| (segR (by decide) r_62065_62095).trans <| segR (by decide) r_62095_62123

end PackLean.D44.Icoinico.KC
