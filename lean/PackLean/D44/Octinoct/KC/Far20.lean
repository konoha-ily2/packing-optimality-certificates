-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f20 of the far segments 20 (v1.0.0 KR/Far20.lean), from the parts KR/Far20_q*.lean.
import PackLean.D44.Octinoct.KR.Far20_q0
import PackLean.D44.Octinoct.KR.Far20_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 18446 から歩 19348 まで（区間 30 本をつないだもの）。 -/
theorem f20 : (toks.drop 18446).foldl (wstepR P sbR) s_18446 = (toks.drop 19348).foldl (wstepR P sbR) s_19348 :=
  (segR (by decide) r_18446_18478).trans <| (segR (by decide) r_18478_18506).trans <| (segR (by decide) r_18506_18537).trans <| (segR (by decide) r_18537_18565).trans <| (segR (by decide) r_18565_18593).trans <| (segR (by decide) r_18593_18625).trans <| (segR (by decide) r_18625_18656).trans <| (segR (by decide) r_18656_18686).trans <| (segR (by decide) r_18686_18715).trans <| (segR (by decide) r_18715_18745).trans <| (segR (by decide) r_18745_18773).trans <| (segR (by decide) r_18773_18805).trans <| (segR (by decide) r_18805_18835).trans <| (segR (by decide) r_18835_18866).trans <| (segR (by decide) r_18866_18893).trans <| (segR (by decide) r_18893_18926).trans <| (segR (by decide) r_18926_18955).trans <| (segR (by decide) r_18955_18984).trans <| (segR (by decide) r_18984_19016).trans <| (segR (by decide) r_19016_19043).trans <| (segR (by decide) r_19043_19076).trans <| (segR (by decide) r_19076_19104).trans <| (segR (by decide) r_19104_19134).trans <| (segR (by decide) r_19134_19162).trans <| (segR (by decide) r_19162_19196).trans <| (segR (by decide) r_19196_19224).trans <| (segR (by decide) r_19224_19260).trans <| (segR (by decide) r_19260_19289).trans <| (segR (by decide) r_19289_19317).trans <| segR (by decide) r_19317_19348

end PackLean.D44.Octinoct.KC
