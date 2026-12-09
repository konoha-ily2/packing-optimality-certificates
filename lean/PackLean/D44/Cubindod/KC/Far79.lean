-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f79 of the far segments 79 (v1.0.0 KR/Far79.lean), from the parts KR/Far79_q*.lean.
import PackLean.D44.Cubindod.KR.Far79_q0
import PackLean.D44.Cubindod.KR.Far79_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 71652 から歩 72555 まで（区間 30 本をつないだもの）。 -/
theorem f79 : (toks.drop 71652).foldl (wstepR P sbR) s_71652 = (toks.drop 72555).foldl (wstepR P sbR) s_72555 :=
  (segR (by decide) r_71652_71686).trans <| (segR (by decide) r_71686_71715).trans <| (segR (by decide) r_71715_71743).trans <| (segR (by decide) r_71743_71772).trans <| (segR (by decide) r_71772_71806).trans <| (segR (by decide) r_71806_71837).trans <| (segR (by decide) r_71837_71865).trans <| (segR (by decide) r_71865_71896).trans <| (segR (by decide) r_71896_71930).trans <| (segR (by decide) r_71930_71955).trans <| (segR (by decide) r_71955_71988).trans <| (segR (by decide) r_71988_72017).trans <| (segR (by decide) r_72017_72044).trans <| (segR (by decide) r_72044_72075).trans <| (segR (by decide) r_72075_72108).trans <| (segR (by decide) r_72108_72136).trans <| (segR (by decide) r_72136_72166).trans <| (segR (by decide) r_72166_72197).trans <| (segR (by decide) r_72197_72224).trans <| (segR (by decide) r_72224_72253).trans <| (segR (by decide) r_72253_72281).trans <| (segR (by decide) r_72281_72313).trans <| (segR (by decide) r_72313_72346).trans <| (segR (by decide) r_72346_72374).trans <| (segR (by decide) r_72374_72399).trans <| (segR (by decide) r_72399_72430).trans <| (segR (by decide) r_72430_72464).trans <| (segR (by decide) r_72464_72497).trans <| (segR (by decide) r_72497_72526).trans <| segR (by decide) r_72526_72555

end PackLean.D44.Cubindod.KC
