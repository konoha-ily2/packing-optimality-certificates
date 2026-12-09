-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f25 of the far segments 25 (v1.0.0 KR/Far25.lean), from the parts KR/Far25_q*.lean.
import PackLean.D44.Octinoct.KR.Far25_q0
import PackLean.D44.Octinoct.KR.Far25_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 23064 から歩 23973 まで（区間 30 本をつないだもの）。 -/
theorem f25 : (toks.drop 23064).foldl (wstepR P sbR) s_23064 = (toks.drop 23973).foldl (wstepR P sbR) s_23973 :=
  (segR (by decide) r_23064_23096).trans <| (segR (by decide) r_23096_23124).trans <| (segR (by decide) r_23124_23157).trans <| (segR (by decide) r_23157_23186).trans <| (segR (by decide) r_23186_23215).trans <| (segR (by decide) r_23215_23245).trans <| (segR (by decide) r_23245_23276).trans <| (segR (by decide) r_23276_23306).trans <| (segR (by decide) r_23306_23335).trans <| (segR (by decide) r_23335_23363).trans <| (segR (by decide) r_23363_23392).trans <| (segR (by decide) r_23392_23425).trans <| (segR (by decide) r_23425_23454).trans <| (segR (by decide) r_23454_23488).trans <| (segR (by decide) r_23488_23516).trans <| (segR (by decide) r_23516_23546).trans <| (segR (by decide) r_23546_23571).trans <| (segR (by decide) r_23571_23603).trans <| (segR (by decide) r_23603_23642).trans <| (segR (by decide) r_23642_23671).trans <| (segR (by decide) r_23671_23700).trans <| (segR (by decide) r_23700_23731).trans <| (segR (by decide) r_23731_23761).trans <| (segR (by decide) r_23761_23789).trans <| (segR (by decide) r_23789_23821).trans <| (segR (by decide) r_23821_23849).trans <| (segR (by decide) r_23849_23879).trans <| (segR (by decide) r_23879_23910).trans <| (segR (by decide) r_23910_23940).trans <| segR (by decide) r_23940_23973

end PackLean.D44.Octinoct.KC
