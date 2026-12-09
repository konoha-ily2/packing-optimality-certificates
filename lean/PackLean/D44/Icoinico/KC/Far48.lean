-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f48 of the far segments 48 (v1.0.0 KR/Far48.lean), from the parts KR/Far48_q*.lean.
import PackLean.D44.Icoinico.KR.Far48_q0
import PackLean.D44.Icoinico.KR.Far48_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 43756 から歩 44651 まで（区間 30 本をつないだもの）。 -/
theorem f48 : (toks.drop 43756).foldl (wstepR P sbR) s_43756 = (toks.drop 44651).foldl (wstepR P sbR) s_44651 :=
  (segR (by decide) r_43756_43784).trans <| (segR (by decide) r_43784_43814).trans <| (segR (by decide) r_43814_43845).trans <| (segR (by decide) r_43845_43875).trans <| (segR (by decide) r_43875_43905).trans <| (segR (by decide) r_43905_43935).trans <| (segR (by decide) r_43935_43966).trans <| (segR (by decide) r_43966_43995).trans <| (segR (by decide) r_43995_44023).trans <| (segR (by decide) r_44023_44051).trans <| (segR (by decide) r_44051_44085).trans <| (segR (by decide) r_44085_44113).trans <| (segR (by decide) r_44113_44144).trans <| (segR (by decide) r_44144_44174).trans <| (segR (by decide) r_44174_44204).trans <| (segR (by decide) r_44204_44232).trans <| (segR (by decide) r_44232_44268).trans <| (segR (by decide) r_44268_44296).trans <| (segR (by decide) r_44296_44324).trans <| (segR (by decide) r_44324_44355).trans <| (segR (by decide) r_44355_44384).trans <| (segR (by decide) r_44384_44413).trans <| (segR (by decide) r_44413_44445).trans <| (segR (by decide) r_44445_44473).trans <| (segR (by decide) r_44473_44503).trans <| (segR (by decide) r_44503_44532).trans <| (segR (by decide) r_44532_44562).trans <| (segR (by decide) r_44562_44590).trans <| (segR (by decide) r_44590_44622).trans <| segR (by decide) r_44622_44651

end PackLean.D44.Icoinico.KC
