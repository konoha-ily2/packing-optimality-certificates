-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f00 of the far segments 00 (v1.0.0 KR/Far00.lean), from the parts KR/Far00_q*.lean.
import PackLean.D44.Icoinico.KR.Far00_q0
import PackLean.D44.Icoinico.KR.Far00_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 0 から歩 1038 まで（区間 30 本をつないだもの）。 -/
theorem f00 : (toks.drop 0).foldl (wstepR P sbR) s_0 = (toks.drop 1038).foldl (wstepR P sbR) s_1038 :=
  (segR (by decide) r_0_74).trans <| (segR (by decide) r_74_111).trans <| (segR (by decide) r_111_145).trans <| (segR (by decide) r_145_182).trans <| (segR (by decide) r_182_216).trans <| (segR (by decide) r_216_257).trans <| (segR (by decide) r_257_285).trans <| (segR (by decide) r_285_332).trans <| (segR (by decide) r_332_368).trans <| (segR (by decide) r_368_396).trans <| (segR (by decide) r_396_437).trans <| (segR (by decide) r_437_471).trans <| (segR (by decide) r_471_501).trans <| (segR (by decide) r_501_532).trans <| (segR (by decide) r_532_562).trans <| (segR (by decide) r_562_591).trans <| (segR (by decide) r_591_622).trans <| (segR (by decide) r_622_651).trans <| (segR (by decide) r_651_681).trans <| (segR (by decide) r_681_716).trans <| (segR (by decide) r_716_747).trans <| (segR (by decide) r_747_781).trans <| (segR (by decide) r_781_819).trans <| (segR (by decide) r_819_850).trans <| (segR (by decide) r_850_885).trans <| (segR (by decide) r_885_919).trans <| (segR (by decide) r_919_949).trans <| (segR (by decide) r_949_981).trans <| (segR (by decide) r_981_1008).trans <| segR (by decide) r_1008_1038

end PackLean.D44.Icoinico.KC
