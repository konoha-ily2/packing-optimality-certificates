-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f12 of the far segments 12 (v1.0.0 KR/Far12.lean), from the parts KR/Far12_q*.lean.
import PackLean.D44.Octinoct.KR.Far12_q0
import PackLean.D44.Octinoct.KR.Far12_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 11209 から歩 12120 まで（区間 30 本をつないだもの）。 -/
theorem f12 : (toks.drop 11209).foldl (wstepR P sbR) s_11209 = (toks.drop 12120).foldl (wstepR P sbR) s_12120 :=
  (segR (by decide) r_11209_11238).trans <| (segR (by decide) r_11238_11268).trans <| (segR (by decide) r_11268_11299).trans <| (segR (by decide) r_11299_11330).trans <| (segR (by decide) r_11330_11362).trans <| (segR (by decide) r_11362_11390).trans <| (segR (by decide) r_11390_11418).trans <| (segR (by decide) r_11418_11451).trans <| (segR (by decide) r_11451_11479).trans <| (segR (by decide) r_11479_11515).trans <| (segR (by decide) r_11515_11544).trans <| (segR (by decide) r_11544_11572).trans <| (segR (by decide) r_11572_11603).trans <| (segR (by decide) r_11603_11635).trans <| (segR (by decide) r_11635_11659).trans <| (segR (by decide) r_11659_11696).trans <| (segR (by decide) r_11696_11724).trans <| (segR (by decide) r_11724_11753).trans <| (segR (by decide) r_11753_11783).trans <| (segR (by decide) r_11783_11811).trans <| (segR (by decide) r_11811_11841).trans <| (segR (by decide) r_11841_11876).trans <| (segR (by decide) r_11876_11906).trans <| (segR (by decide) r_11906_11935).trans <| (segR (by decide) r_11935_11968).trans <| (segR (by decide) r_11968_11996).trans <| (segR (by decide) r_11996_12029).trans <| (segR (by decide) r_12029_12054).trans <| (segR (by decide) r_12054_12084).trans <| segR (by decide) r_12084_12120

end PackLean.D44.Octinoct.KC
