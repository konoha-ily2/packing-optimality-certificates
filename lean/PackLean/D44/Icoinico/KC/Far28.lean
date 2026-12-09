-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f28 of the far segments 28 (v1.0.0 KR/Far28.lean), from the parts KR/Far28_q*.lean.
import PackLean.D44.Icoinico.KR.Far28_q0
import PackLean.D44.Icoinico.KR.Far28_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 25405 から歩 26304 まで（区間 30 本をつないだもの）。 -/
theorem f28 : (toks.drop 25405).foldl (wstepR P sbR) s_25405 = (toks.drop 26304).foldl (wstepR P sbR) s_26304 :=
  (segR (by decide) r_25405_25435).trans <| (segR (by decide) r_25435_25464).trans <| (segR (by decide) r_25464_25493).trans <| (segR (by decide) r_25493_25522).trans <| (segR (by decide) r_25522_25556).trans <| (segR (by decide) r_25556_25584).trans <| (segR (by decide) r_25584_25612).trans <| (segR (by decide) r_25612_25643).trans <| (segR (by decide) r_25643_25676).trans <| (segR (by decide) r_25676_25702).trans <| (segR (by decide) r_25702_25732).trans <| (segR (by decide) r_25732_25759).trans <| (segR (by decide) r_25759_25795).trans <| (segR (by decide) r_25795_25826).trans <| (segR (by decide) r_25826_25855).trans <| (segR (by decide) r_25855_25884).trans <| (segR (by decide) r_25884_25915).trans <| (segR (by decide) r_25915_25945).trans <| (segR (by decide) r_25945_25976).trans <| (segR (by decide) r_25976_26004).trans <| (segR (by decide) r_26004_26033).trans <| (segR (by decide) r_26033_26066).trans <| (segR (by decide) r_26066_26094).trans <| (segR (by decide) r_26094_26125).trans <| (segR (by decide) r_26125_26156).trans <| (segR (by decide) r_26156_26183).trans <| (segR (by decide) r_26183_26214).trans <| (segR (by decide) r_26214_26245).trans <| (segR (by decide) r_26245_26274).trans <| segR (by decide) r_26274_26304

end PackLean.D44.Icoinico.KC
