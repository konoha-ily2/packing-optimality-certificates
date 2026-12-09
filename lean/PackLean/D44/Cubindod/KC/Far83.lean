-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f83 of the far segments 83 (v1.0.0 KR/Far83.lean), from the parts KR/Far83_q*.lean.
import PackLean.D44.Cubindod.KR.Far83_q0
import PackLean.D44.Cubindod.KR.Far83_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 75248 から歩 76143 まで（区間 30 本をつないだもの）。 -/
theorem f83 : (toks.drop 75248).foldl (wstepR P sbR) s_75248 = (toks.drop 76143).foldl (wstepR P sbR) s_76143 :=
  (segR (by decide) r_75248_75277).trans <| (segR (by decide) r_75277_75305).trans <| (segR (by decide) r_75305_75337).trans <| (segR (by decide) r_75337_75370).trans <| (segR (by decide) r_75370_75400).trans <| (segR (by decide) r_75400_75428).trans <| (segR (by decide) r_75428_75457).trans <| (segR (by decide) r_75457_75491).trans <| (segR (by decide) r_75491_75520).trans <| (segR (by decide) r_75520_75550).trans <| (segR (by decide) r_75550_75581).trans <| (segR (by decide) r_75581_75610).trans <| (segR (by decide) r_75610_75641).trans <| (segR (by decide) r_75641_75672).trans <| (segR (by decide) r_75672_75703).trans <| (segR (by decide) r_75703_75729).trans <| (segR (by decide) r_75729_75759).trans <| (segR (by decide) r_75759_75794).trans <| (segR (by decide) r_75794_75820).trans <| (segR (by decide) r_75820_75847).trans <| (segR (by decide) r_75847_75881).trans <| (segR (by decide) r_75881_75908).trans <| (segR (by decide) r_75908_75938).trans <| (segR (by decide) r_75938_75966).trans <| (segR (by decide) r_75966_75994).trans <| (segR (by decide) r_75994_76026).trans <| (segR (by decide) r_76026_76058).trans <| (segR (by decide) r_76058_76085).trans <| (segR (by decide) r_76085_76115).trans <| segR (by decide) r_76115_76143

end PackLean.D44.Cubindod.KC
