-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f05 of the far segments 05 (v1.0.0 KR/Far05.lean), from the parts KR/Far05_q*.lean.
import PackLean.D44.Octinoct.KR.Far05_q0
import PackLean.D44.Octinoct.KR.Far05_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 4815 から歩 5714 まで（区間 30 本をつないだもの）。 -/
theorem f05 : (toks.drop 4815).foldl (wstepR P sbR) s_4815 = (toks.drop 5714).foldl (wstepR P sbR) s_5714 :=
  (segR (by decide) r_4815_4843).trans <| (segR (by decide) r_4843_4872).trans <| (segR (by decide) r_4872_4904).trans <| (segR (by decide) r_4904_4934).trans <| (segR (by decide) r_4934_4963).trans <| (segR (by decide) r_4963_4993).trans <| (segR (by decide) r_4993_5025).trans <| (segR (by decide) r_5025_5055).trans <| (segR (by decide) r_5055_5086).trans <| (segR (by decide) r_5086_5114).trans <| (segR (by decide) r_5114_5145).trans <| (segR (by decide) r_5145_5174).trans <| (segR (by decide) r_5174_5206).trans <| (segR (by decide) r_5206_5236).trans <| (segR (by decide) r_5236_5264).trans <| (segR (by decide) r_5264_5294).trans <| (segR (by decide) r_5294_5325).trans <| (segR (by decide) r_5325_5354).trans <| (segR (by decide) r_5354_5386).trans <| (segR (by decide) r_5386_5415).trans <| (segR (by decide) r_5415_5446).trans <| (segR (by decide) r_5446_5472).trans <| (segR (by decide) r_5472_5506).trans <| (segR (by decide) r_5506_5535).trans <| (segR (by decide) r_5535_5562).trans <| (segR (by decide) r_5562_5594).trans <| (segR (by decide) r_5594_5623).trans <| (segR (by decide) r_5623_5652).trans <| (segR (by decide) r_5652_5683).trans <| segR (by decide) r_5683_5714

end PackLean.D44.Octinoct.KC
