-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f32 of the far segments 32 (v1.0.0 KR/Far32.lean), from the parts KR/Far32_q*.lean.
import PackLean.D44.Icoinico.KR.Far32_q0
import PackLean.D44.Icoinico.KR.Far32_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 29001 から歩 29906 まで（区間 30 本をつないだもの）。 -/
theorem f32 : (toks.drop 29001).foldl (wstepR P sbR) s_29001 = (toks.drop 29906).foldl (wstepR P sbR) s_29906 :=
  (segR (by decide) r_29001_29034).trans <| (segR (by decide) r_29034_29063).trans <| (segR (by decide) r_29063_29094).trans <| (segR (by decide) r_29094_29124).trans <| (segR (by decide) r_29124_29153).trans <| (segR (by decide) r_29153_29185).trans <| (segR (by decide) r_29185_29214).trans <| (segR (by decide) r_29214_29244).trans <| (segR (by decide) r_29244_29274).trans <| (segR (by decide) r_29274_29303).trans <| (segR (by decide) r_29303_29335).trans <| (segR (by decide) r_29335_29364).trans <| (segR (by decide) r_29364_29394).trans <| (segR (by decide) r_29394_29425).trans <| (segR (by decide) r_29425_29454).trans <| (segR (by decide) r_29454_29484).trans <| (segR (by decide) r_29484_29516).trans <| (segR (by decide) r_29516_29545).trans <| (segR (by decide) r_29545_29574).trans <| (segR (by decide) r_29574_29605).trans <| (segR (by decide) r_29605_29632).trans <| (segR (by decide) r_29632_29663).trans <| (segR (by decide) r_29663_29695).trans <| (segR (by decide) r_29695_29725).trans <| (segR (by decide) r_29725_29753).trans <| (segR (by decide) r_29753_29784).trans <| (segR (by decide) r_29784_29815).trans <| (segR (by decide) r_29815_29844).trans <| (segR (by decide) r_29844_29875).trans <| segR (by decide) r_29875_29906

end PackLean.D44.Icoinico.KC
