-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f19 of the far segments 19 (v1.0.0 KR/Far19.lean), from the parts KR/Far19_q*.lean.
import PackLean.D44.Icoinico.KR.Far19_q0
import PackLean.D44.Icoinico.KR.Far19_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 17304 から歩 18207 まで（区間 30 本をつないだもの）。 -/
theorem f19 : (toks.drop 17304).foldl (wstepR P sbR) s_17304 = (toks.drop 18207).foldl (wstepR P sbR) s_18207 :=
  (segR (by decide) r_17304_17333).trans <| (segR (by decide) r_17333_17362).trans <| (segR (by decide) r_17362_17395).trans <| (segR (by decide) r_17395_17425).trans <| (segR (by decide) r_17425_17453).trans <| (segR (by decide) r_17453_17482).trans <| (segR (by decide) r_17482_17513).trans <| (segR (by decide) r_17513_17543).trans <| (segR (by decide) r_17543_17572).trans <| (segR (by decide) r_17572_17602).trans <| (segR (by decide) r_17602_17630).trans <| (segR (by decide) r_17630_17670).trans <| (segR (by decide) r_17670_17696).trans <| (segR (by decide) r_17696_17724).trans <| (segR (by decide) r_17724_17759).trans <| (segR (by decide) r_17759_17789).trans <| (segR (by decide) r_17789_17817).trans <| (segR (by decide) r_17817_17846).trans <| (segR (by decide) r_17846_17876).trans <| (segR (by decide) r_17876_17905).trans <| (segR (by decide) r_17905_17936).trans <| (segR (by decide) r_17936_17967).trans <| (segR (by decide) r_17967_17995).trans <| (segR (by decide) r_17995_18027).trans <| (segR (by decide) r_18027_18055).trans <| (segR (by decide) r_18055_18083).trans <| (segR (by decide) r_18083_18117).trans <| (segR (by decide) r_18117_18144).trans <| (segR (by decide) r_18144_18172).trans <| segR (by decide) r_18172_18207

end PackLean.D44.Icoinico.KC
