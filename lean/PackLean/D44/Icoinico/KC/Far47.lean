-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f47 of the far segments 47 (v1.0.0 KR/Far47.lean), from the parts KR/Far47_q*.lean.
import PackLean.D44.Icoinico.KR.Far47_q0
import PackLean.D44.Icoinico.KR.Far47_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 42854 から歩 43756 まで（区間 30 本をつないだもの）。 -/
theorem f47 : (toks.drop 42854).foldl (wstepR P sbR) s_42854 = (toks.drop 43756).foldl (wstepR P sbR) s_43756 :=
  (segR (by decide) r_42854_42886).trans <| (segR (by decide) r_42886_42916).trans <| (segR (by decide) r_42916_42942).trans <| (segR (by decide) r_42942_42971).trans <| (segR (by decide) r_42971_43000).trans <| (segR (by decide) r_43000_43036).trans <| (segR (by decide) r_43036_43066).trans <| (segR (by decide) r_43066_43096).trans <| (segR (by decide) r_43096_43124).trans <| (segR (by decide) r_43124_43153).trans <| (segR (by decide) r_43153_43183).trans <| (segR (by decide) r_43183_43212).trans <| (segR (by decide) r_43212_43244).trans <| (segR (by decide) r_43244_43274).trans <| (segR (by decide) r_43274_43305).trans <| (segR (by decide) r_43305_43335).trans <| (segR (by decide) r_43335_43365).trans <| (segR (by decide) r_43365_43395).trans <| (segR (by decide) r_43395_43425).trans <| (segR (by decide) r_43425_43454).trans <| (segR (by decide) r_43454_43484).trans <| (segR (by decide) r_43484_43514).trans <| (segR (by decide) r_43514_43543).trans <| (segR (by decide) r_43543_43573).trans <| (segR (by decide) r_43573_43604).trans <| (segR (by decide) r_43604_43633).trans <| (segR (by decide) r_43633_43667).trans <| (segR (by decide) r_43667_43697).trans <| (segR (by decide) r_43697_43725).trans <| segR (by decide) r_43725_43756

end PackLean.D44.Icoinico.KC
