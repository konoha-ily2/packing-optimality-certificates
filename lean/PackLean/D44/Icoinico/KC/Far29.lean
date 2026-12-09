-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f29 of the far segments 29 (v1.0.0 KR/Far29.lean), from the parts KR/Far29_q*.lean.
import PackLean.D44.Icoinico.KR.Far29_q0
import PackLean.D44.Icoinico.KR.Far29_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 26304 から歩 27205 まで（区間 30 本をつないだもの）。 -/
theorem f29 : (toks.drop 26304).foldl (wstepR P sbR) s_26304 = (toks.drop 27205).foldl (wstepR P sbR) s_27205 :=
  (segR (by decide) r_26304_26336).trans <| (segR (by decide) r_26336_26364).trans <| (segR (by decide) r_26364_26395).trans <| (segR (by decide) r_26395_26425).trans <| (segR (by decide) r_26425_26453).trans <| (segR (by decide) r_26453_26484).trans <| (segR (by decide) r_26484_26515).trans <| (segR (by decide) r_26515_26541).trans <| (segR (by decide) r_26541_26575).trans <| (segR (by decide) r_26575_26602).trans <| (segR (by decide) r_26602_26632).trans <| (segR (by decide) r_26632_26667).trans <| (segR (by decide) r_26667_26693).trans <| (segR (by decide) r_26693_26720).trans <| (segR (by decide) r_26720_26753).trans <| (segR (by decide) r_26753_26787).trans <| (segR (by decide) r_26787_26815).trans <| (segR (by decide) r_26815_26843).trans <| (segR (by decide) r_26843_26877).trans <| (segR (by decide) r_26877_26908).trans <| (segR (by decide) r_26908_26936).trans <| (segR (by decide) r_26936_26964).trans <| (segR (by decide) r_26964_26993).trans <| (segR (by decide) r_26993_27025).trans <| (segR (by decide) r_27025_27052).trans <| (segR (by decide) r_27052_27081).trans <| (segR (by decide) r_27081_27114).trans <| (segR (by decide) r_27114_27144).trans <| (segR (by decide) r_27144_27176).trans <| segR (by decide) r_27176_27205

end PackLean.D44.Icoinico.KC
