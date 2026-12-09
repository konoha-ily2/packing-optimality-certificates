-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f57 of the far segments 57 (v1.0.0 KR/Far57.lean), from the parts KR/Far57_q*.lean.
import PackLean.D44.Cubindod.KR.Far57_q0
import PackLean.D44.Cubindod.KR.Far57_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 51853 から歩 52755 まで（区間 30 本をつないだもの）。 -/
theorem f57 : (toks.drop 51853).foldl (wstepR P sbR) s_51853 = (toks.drop 52755).foldl (wstepR P sbR) s_52755 :=
  (segR (by decide) r_51853_51882).trans <| (segR (by decide) r_51882_51912).trans <| (segR (by decide) r_51912_51941).trans <| (segR (by decide) r_51941_51973).trans <| (segR (by decide) r_51973_52004).trans <| (segR (by decide) r_52004_52035).trans <| (segR (by decide) r_52035_52065).trans <| (segR (by decide) r_52065_52094).trans <| (segR (by decide) r_52094_52125).trans <| (segR (by decide) r_52125_52154).trans <| (segR (by decide) r_52154_52184).trans <| (segR (by decide) r_52184_52213).trans <| (segR (by decide) r_52213_52240).trans <| (segR (by decide) r_52240_52274).trans <| (segR (by decide) r_52274_52308).trans <| (segR (by decide) r_52308_52336).trans <| (segR (by decide) r_52336_52367).trans <| (segR (by decide) r_52367_52396).trans <| (segR (by decide) r_52396_52425).trans <| (segR (by decide) r_52425_52455).trans <| (segR (by decide) r_52455_52485).trans <| (segR (by decide) r_52485_52516).trans <| (segR (by decide) r_52516_52545).trans <| (segR (by decide) r_52545_52574).trans <| (segR (by decide) r_52574_52607).trans <| (segR (by decide) r_52607_52635).trans <| (segR (by decide) r_52635_52664).trans <| (segR (by decide) r_52664_52697).trans <| (segR (by decide) r_52697_52726).trans <| segR (by decide) r_52726_52755

end PackLean.D44.Cubindod.KC
