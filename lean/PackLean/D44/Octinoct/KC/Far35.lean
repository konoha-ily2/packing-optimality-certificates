-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f35 of the far segments 35 (v1.0.0 KR/Far35.lean), from the parts KR/Far35_q*.lean.
import PackLean.D44.Octinoct.KR.Far35_q0
import PackLean.D44.Octinoct.KR.Far35_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 32327 から歩 33348 まで（区間 30 本をつないだもの）。 -/
theorem f35 : (toks.drop 32327).foldl (wstepR P sbR) s_32327 = (toks.drop 33348).foldl (wstepR P sbR) s_33348 :=
  (segR (by decide) r_32327_32360).trans <| (segR (by decide) r_32360_32388).trans <| (segR (by decide) r_32388_32417).trans <| (segR (by decide) r_32417_32449).trans <| (segR (by decide) r_32449_32474).trans <| (segR (by decide) r_32474_32508).trans <| (segR (by decide) r_32508_32533).trans <| (segR (by decide) r_32533_32564).trans <| (segR (by decide) r_32564_32594).trans <| (segR (by decide) r_32594_32624).trans <| (segR (by decide) r_32624_32654).trans <| (segR (by decide) r_32654_32682).trans <| (segR (by decide) r_32682_32721).trans <| (segR (by decide) r_32721_32756).trans <| (segR (by decide) r_32756_32789).trans <| (segR (by decide) r_32789_32822).trans <| (segR (by decide) r_32822_32854).trans <| (segR (by decide) r_32854_32883).trans <| (segR (by decide) r_32883_32933).trans <| (segR (by decide) r_32933_32972).trans <| (segR (by decide) r_32972_33017).trans <| (segR (by decide) r_33017_33049).trans <| (segR (by decide) r_33049_33085).trans <| (segR (by decide) r_33085_33134).trans <| (segR (by decide) r_33134_33170).trans <| (segR (by decide) r_33170_33229).trans <| (segR (by decide) r_33229_33259).trans <| (segR (by decide) r_33259_33283).trans <| (segR (by decide) r_33283_33310).trans <| segR (by decide) r_33310_33348

end PackLean.D44.Octinoct.KC
