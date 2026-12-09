-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f51 of the far segments 51 (v1.0.0 KR/Far51.lean), from the parts KR/Far51_q*.lean.
import PackLean.D44.Icoinico.KR.Far51_q0
import PackLean.D44.Icoinico.KR.Far51_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 46456 から歩 47355 まで（区間 30 本をつないだもの）。 -/
theorem f51 : (toks.drop 46456).foldl (wstepR P sbR) s_46456 = (toks.drop 47355).foldl (wstepR P sbR) s_47355 :=
  (segR (by decide) r_46456_46484).trans <| (segR (by decide) r_46484_46517).trans <| (segR (by decide) r_46517_46542).trans <| (segR (by decide) r_46542_46573).trans <| (segR (by decide) r_46573_46606).trans <| (segR (by decide) r_46606_46634).trans <| (segR (by decide) r_46634_46663).trans <| (segR (by decide) r_46663_46696).trans <| (segR (by decide) r_46696_46726).trans <| (segR (by decide) r_46726_46753).trans <| (segR (by decide) r_46753_46784).trans <| (segR (by decide) r_46784_46814).trans <| (segR (by decide) r_46814_46843).trans <| (segR (by decide) r_46843_46874).trans <| (segR (by decide) r_46874_46901).trans <| (segR (by decide) r_46901_46935).trans <| (segR (by decide) r_46935_46966).trans <| (segR (by decide) r_46966_46996).trans <| (segR (by decide) r_46996_47027).trans <| (segR (by decide) r_47027_47055).trans <| (segR (by decide) r_47055_47085).trans <| (segR (by decide) r_47085_47114).trans <| (segR (by decide) r_47114_47144).trans <| (segR (by decide) r_47144_47174).trans <| (segR (by decide) r_47174_47204).trans <| (segR (by decide) r_47204_47235).trans <| (segR (by decide) r_47235_47267).trans <| (segR (by decide) r_47267_47293).trans <| (segR (by decide) r_47293_47322).trans <| segR (by decide) r_47322_47355

end PackLean.D44.Icoinico.KC
