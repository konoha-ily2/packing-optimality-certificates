-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f92 of the far segments 92 (v1.0.0 KR/Far92.lean), from the parts KR/Far92_q*.lean.
import PackLean.D44.Cubindod.KR.Far92_q0
import PackLean.D44.Cubindod.KR.Far92_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 83337 から歩 84232 まで（区間 30 本をつないだもの）。 -/
theorem f92 : (toks.drop 83337).foldl (wstepR P sbR) s_83337 = (toks.drop 84232).foldl (wstepR P sbR) s_84232 :=
  (segR (by decide) r_83337_83365).trans <| (segR (by decide) r_83365_83395).trans <| (segR (by decide) r_83395_83432).trans <| (segR (by decide) r_83432_83458).trans <| (segR (by decide) r_83458_83488).trans <| (segR (by decide) r_83488_83519).trans <| (segR (by decide) r_83519_83548).trans <| (segR (by decide) r_83548_83579).trans <| (segR (by decide) r_83579_83605).trans <| (segR (by decide) r_83605_83634).trans <| (segR (by decide) r_83634_83666).trans <| (segR (by decide) r_83666_83697).trans <| (segR (by decide) r_83697_83725).trans <| (segR (by decide) r_83725_83757).trans <| (segR (by decide) r_83757_83782).trans <| (segR (by decide) r_83782_83818).trans <| (segR (by decide) r_83818_83847).trans <| (segR (by decide) r_83847_83875).trans <| (segR (by decide) r_83875_83906).trans <| (segR (by decide) r_83906_83934).trans <| (segR (by decide) r_83934_83967).trans <| (segR (by decide) r_83967_83997).trans <| (segR (by decide) r_83997_84024).trans <| (segR (by decide) r_84024_84056).trans <| (segR (by decide) r_84056_84088).trans <| (segR (by decide) r_84088_84113).trans <| (segR (by decide) r_84113_84147).trans <| (segR (by decide) r_84147_84177).trans <| (segR (by decide) r_84177_84206).trans <| segR (by decide) r_84206_84232

end PackLean.D44.Cubindod.KC
