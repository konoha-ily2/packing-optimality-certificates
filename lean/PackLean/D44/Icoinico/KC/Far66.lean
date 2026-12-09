-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f66 of the far segments 66 (v1.0.0 KR/Far66.lean), from the parts KR/Far66_q*.lean.
import PackLean.D44.Icoinico.KR.Far66_q0
import PackLean.D44.Icoinico.KR.Far66_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 60321 から歩 61221 まで（区間 30 本をつないだもの）。 -/
theorem f66 : (toks.drop 60321).foldl (wstepR P sbR) s_60321 = (toks.drop 61221).foldl (wstepR P sbR) s_61221 :=
  (segR (by decide) r_60321_60353).trans <| (segR (by decide) r_60353_60384).trans <| (segR (by decide) r_60384_60413).trans <| (segR (by decide) r_60413_60442).trans <| (segR (by decide) r_60442_60474).trans <| (segR (by decide) r_60474_60503).trans <| (segR (by decide) r_60503_60531).trans <| (segR (by decide) r_60531_60562).trans <| (segR (by decide) r_60562_60593).trans <| (segR (by decide) r_60593_60621).trans <| (segR (by decide) r_60621_60651).trans <| (segR (by decide) r_60651_60682).trans <| (segR (by decide) r_60682_60714).trans <| (segR (by decide) r_60714_60742).trans <| (segR (by decide) r_60742_60771).trans <| (segR (by decide) r_60771_60804).trans <| (segR (by decide) r_60804_60832).trans <| (segR (by decide) r_60832_60863).trans <| (segR (by decide) r_60863_60892).trans <| (segR (by decide) r_60892_60923).trans <| (segR (by decide) r_60923_60953).trans <| (segR (by decide) r_60953_60982).trans <| (segR (by decide) r_60982_61013).trans <| (segR (by decide) r_61013_61042).trans <| (segR (by decide) r_61042_61072).trans <| (segR (by decide) r_61072_61100).trans <| (segR (by decide) r_61100_61130).trans <| (segR (by decide) r_61130_61163).trans <| (segR (by decide) r_61163_61191).trans <| segR (by decide) r_61191_61221

end PackLean.D44.Icoinico.KC
