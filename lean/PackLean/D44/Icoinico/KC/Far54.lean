-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f54 of the far segments 54 (v1.0.0 KR/Far54.lean), from the parts KR/Far54_q*.lean.
import PackLean.D44.Icoinico.KR.Far54_q0
import PackLean.D44.Icoinico.KR.Far54_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 49319 から歩 50294 まで（区間 30 本をつないだもの）。 -/
theorem f54 : (toks.drop 49319).foldl (wstepR P sbR) s_49319 = (toks.drop 50294).foldl (wstepR P sbR) s_50294 :=
  (segR (by decide) r_49319_49353).trans <| (segR (by decide) r_49353_49383).trans <| (segR (by decide) r_49383_49410).trans <| (segR (by decide) r_49410_49438).trans <| (segR (by decide) r_49438_49488).trans <| (segR (by decide) r_49488_49538).trans <| (segR (by decide) r_49538_49586).trans <| (segR (by decide) r_49586_49617).trans <| (segR (by decide) r_49617_49651).trans <| (segR (by decide) r_49651_49684).trans <| (segR (by decide) r_49684_49712).trans <| (segR (by decide) r_49712_49745).trans <| (segR (by decide) r_49745_49774).trans <| (segR (by decide) r_49774_49808).trans <| (segR (by decide) r_49808_49839).trans <| (segR (by decide) r_49839_49872).trans <| (segR (by decide) r_49872_49900).trans <| (segR (by decide) r_49900_49933).trans <| (segR (by decide) r_49933_49961).trans <| (segR (by decide) r_49961_49990).trans <| (segR (by decide) r_49990_50020).trans <| (segR (by decide) r_50020_50047).trans <| (segR (by decide) r_50047_50078).trans <| (segR (by decide) r_50078_50110).trans <| (segR (by decide) r_50110_50138).trans <| (segR (by decide) r_50138_50171).trans <| (segR (by decide) r_50171_50202).trans <| (segR (by decide) r_50202_50235).trans <| (segR (by decide) r_50235_50263).trans <| segR (by decide) r_50263_50294

end PackLean.D44.Icoinico.KC
