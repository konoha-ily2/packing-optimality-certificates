-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f07 of the far segments 07 (v1.0.0 KR/Far07.lean), from the parts KR/Far07_q*.lean.
import PackLean.D44.Octinoct.KR.Far07_q0
import PackLean.D44.Octinoct.KR.Far07_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 6613 から歩 7516 まで（区間 30 本をつないだもの）。 -/
theorem f07 : (toks.drop 6613).foldl (wstepR P sbR) s_6613 = (toks.drop 7516).foldl (wstepR P sbR) s_7516 :=
  (segR (by decide) r_6613_6645).trans <| (segR (by decide) r_6645_6675).trans <| (segR (by decide) r_6675_6704).trans <| (segR (by decide) r_6704_6736).trans <| (segR (by decide) r_6736_6766).trans <| (segR (by decide) r_6766_6796).trans <| (segR (by decide) r_6796_6826).trans <| (segR (by decide) r_6826_6856).trans <| (segR (by decide) r_6856_6885).trans <| (segR (by decide) r_6885_6916).trans <| (segR (by decide) r_6916_6947).trans <| (segR (by decide) r_6947_6976).trans <| (segR (by decide) r_6976_7007).trans <| (segR (by decide) r_7007_7034).trans <| (segR (by decide) r_7034_7067).trans <| (segR (by decide) r_7067_7097).trans <| (segR (by decide) r_7097_7127).trans <| (segR (by decide) r_7127_7157).trans <| (segR (by decide) r_7157_7182).trans <| (segR (by decide) r_7182_7215).trans <| (segR (by decide) r_7215_7247).trans <| (segR (by decide) r_7247_7276).trans <| (segR (by decide) r_7276_7305).trans <| (segR (by decide) r_7305_7335).trans <| (segR (by decide) r_7335_7365).trans <| (segR (by decide) r_7365_7395).trans <| (segR (by decide) r_7395_7425).trans <| (segR (by decide) r_7425_7456).trans <| (segR (by decide) r_7456_7485).trans <| segR (by decide) r_7485_7516

end PackLean.D44.Octinoct.KC
