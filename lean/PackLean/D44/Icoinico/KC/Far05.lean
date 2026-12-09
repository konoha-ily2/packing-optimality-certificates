-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f05 of the far segments 05 (v1.0.0 KR/Far05.lean), from the parts KR/Far05_q*.lean.
import PackLean.D44.Icoinico.KR.Far05_q0
import PackLean.D44.Icoinico.KR.Far05_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 4702 から歩 5602 まで（区間 30 本をつないだもの）。 -/
theorem f05 : (toks.drop 4702).foldl (wstepR P sbR) s_4702 = (toks.drop 5602).foldl (wstepR P sbR) s_5602 :=
  (segR (by decide) r_4702_4732).trans <| (segR (by decide) r_4732_4760).trans <| (segR (by decide) r_4760_4789).trans <| (segR (by decide) r_4789_4825).trans <| (segR (by decide) r_4825_4854).trans <| (segR (by decide) r_4854_4882).trans <| (segR (by decide) r_4882_4913).trans <| (segR (by decide) r_4913_4944).trans <| (segR (by decide) r_4944_4974).trans <| (segR (by decide) r_4974_5002).trans <| (segR (by decide) r_5002_5033).trans <| (segR (by decide) r_5033_5063).trans <| (segR (by decide) r_5063_5094).trans <| (segR (by decide) r_5094_5125).trans <| (segR (by decide) r_5125_5154).trans <| (segR (by decide) r_5154_5184).trans <| (segR (by decide) r_5184_5214).trans <| (segR (by decide) r_5214_5246).trans <| (segR (by decide) r_5246_5274).trans <| (segR (by decide) r_5274_5303).trans <| (segR (by decide) r_5303_5334).trans <| (segR (by decide) r_5334_5364).trans <| (segR (by decide) r_5364_5396).trans <| (segR (by decide) r_5396_5423).trans <| (segR (by decide) r_5423_5455).trans <| (segR (by decide) r_5455_5483).trans <| (segR (by decide) r_5483_5513).trans <| (segR (by decide) r_5513_5545).trans <| (segR (by decide) r_5545_5572).trans <| segR (by decide) r_5572_5602

end PackLean.D44.Icoinico.KC
