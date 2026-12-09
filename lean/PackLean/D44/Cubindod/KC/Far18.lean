-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f18 of the far segments 18 (v1.0.0 KR/Far18.lean), from the parts KR/Far18_q*.lean.
import PackLean.D44.Cubindod.KR.Far18_q0
import PackLean.D44.Cubindod.KR.Far18_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 16367 から歩 17268 まで（区間 30 本をつないだもの）。 -/
theorem f18 : (toks.drop 16367).foldl (wstepR P sbR) s_16367 = (toks.drop 17268).foldl (wstepR P sbR) s_17268 :=
  (segR (by decide) r_16367_16395).trans <| (segR (by decide) r_16395_16430).trans <| (segR (by decide) r_16430_16460).trans <| (segR (by decide) r_16460_16488).trans <| (segR (by decide) r_16488_16519).trans <| (segR (by decide) r_16519_16545).trans <| (segR (by decide) r_16545_16579).trans <| (segR (by decide) r_16579_16609).trans <| (segR (by decide) r_16609_16637).trans <| (segR (by decide) r_16637_16669).trans <| (segR (by decide) r_16669_16697).trans <| (segR (by decide) r_16697_16729).trans <| (segR (by decide) r_16729_16759).trans <| (segR (by decide) r_16759_16788).trans <| (segR (by decide) r_16788_16816).trans <| (segR (by decide) r_16816_16848).trans <| (segR (by decide) r_16848_16876).trans <| (segR (by decide) r_16876_16912).trans <| (segR (by decide) r_16912_16943).trans <| (segR (by decide) r_16943_16968).trans <| (segR (by decide) r_16968_17002).trans <| (segR (by decide) r_17002_17029).trans <| (segR (by decide) r_17029_17061).trans <| (segR (by decide) r_17061_17090).trans <| (segR (by decide) r_17090_17118).trans <| (segR (by decide) r_17118_17149).trans <| (segR (by decide) r_17149_17179).trans <| (segR (by decide) r_17179_17209).trans <| (segR (by decide) r_17209_17239).trans <| segR (by decide) r_17239_17268

end PackLean.D44.Cubindod.KC
