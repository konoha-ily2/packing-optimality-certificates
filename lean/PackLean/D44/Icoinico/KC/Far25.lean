-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f25 of the far segments 25 (v1.0.0 KR/Far25.lean), from the parts KR/Far25_q*.lean.
import PackLean.D44.Icoinico.KR.Far25_q0
import PackLean.D44.Icoinico.KR.Far25_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 22704 から歩 23605 まで（区間 30 本をつないだもの）。 -/
theorem f25 : (toks.drop 22704).foldl (wstepR P sbR) s_22704 = (toks.drop 23605).foldl (wstepR P sbR) s_23605 :=
  (segR (by decide) r_22704_22733).trans <| (segR (by decide) r_22733_22763).trans <| (segR (by decide) r_22763_22793).trans <| (segR (by decide) r_22793_22822).trans <| (segR (by decide) r_22822_22850).trans <| (segR (by decide) r_22850_22882).trans <| (segR (by decide) r_22882_22915).trans <| (segR (by decide) r_22915_22944).trans <| (segR (by decide) r_22944_22974).trans <| (segR (by decide) r_22974_23003).trans <| (segR (by decide) r_23003_23034).trans <| (segR (by decide) r_23034_23063).trans <| (segR (by decide) r_23063_23092).trans <| (segR (by decide) r_23092_23125).trans <| (segR (by decide) r_23125_23153).trans <| (segR (by decide) r_23153_23184).trans <| (segR (by decide) r_23184_23215).trans <| (segR (by decide) r_23215_23244).trans <| (segR (by decide) r_23244_23275).trans <| (segR (by decide) r_23275_23305).trans <| (segR (by decide) r_23305_23335).trans <| (segR (by decide) r_23335_23363).trans <| (segR (by decide) r_23363_23392).trans <| (segR (by decide) r_23392_23426).trans <| (segR (by decide) r_23426_23453).trans <| (segR (by decide) r_23453_23484).trans <| (segR (by decide) r_23484_23511).trans <| (segR (by decide) r_23511_23542).trans <| (segR (by decide) r_23542_23574).trans <| segR (by decide) r_23574_23605

end PackLean.D44.Icoinico.KC
