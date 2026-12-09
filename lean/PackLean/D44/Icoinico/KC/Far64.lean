-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f64 of the far segments 64 (v1.0.0 KR/Far64.lean), from the parts KR/Far64_q*.lean.
import PackLean.D44.Icoinico.KR.Far64_q0
import PackLean.D44.Icoinico.KR.Far64_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 58523 から歩 59423 まで（区間 30 本をつないだもの）。 -/
theorem f64 : (toks.drop 58523).foldl (wstepR P sbR) s_58523 = (toks.drop 59423).foldl (wstepR P sbR) s_59423 :=
  (segR (by decide) r_58523_58554).trans <| (segR (by decide) r_58554_58582).trans <| (segR (by decide) r_58582_58613).trans <| (segR (by decide) r_58613_58644).trans <| (segR (by decide) r_58644_58674).trans <| (segR (by decide) r_58674_58703).trans <| (segR (by decide) r_58703_58734).trans <| (segR (by decide) r_58734_58763).trans <| (segR (by decide) r_58763_58793).trans <| (segR (by decide) r_58793_58822).trans <| (segR (by decide) r_58822_58852).trans <| (segR (by decide) r_58852_58885).trans <| (segR (by decide) r_58885_58913).trans <| (segR (by decide) r_58913_58941).trans <| (segR (by decide) r_58941_58971).trans <| (segR (by decide) r_58971_59004).trans <| (segR (by decide) r_59004_59035).trans <| (segR (by decide) r_59035_59064).trans <| (segR (by decide) r_59064_59091).trans <| (segR (by decide) r_59091_59121).trans <| (segR (by decide) r_59121_59151).trans <| (segR (by decide) r_59151_59182).trans <| (segR (by decide) r_59182_59212).trans <| (segR (by decide) r_59212_59245).trans <| (segR (by decide) r_59245_59275).trans <| (segR (by decide) r_59275_59302).trans <| (segR (by decide) r_59302_59332).trans <| (segR (by decide) r_59332_59361).trans <| (segR (by decide) r_59361_59394).trans <| segR (by decide) r_59394_59423

end PackLean.D44.Icoinico.KC
