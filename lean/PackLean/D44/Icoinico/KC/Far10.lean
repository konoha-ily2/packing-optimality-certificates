-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f10 of the far segments 10 (v1.0.0 KR/Far10.lean), from the parts KR/Far10_q*.lean.
import PackLean.D44.Icoinico.KR.Far10_q0
import PackLean.D44.Icoinico.KR.Far10_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 9203 から歩 10107 まで（区間 30 本をつないだもの）。 -/
theorem f10 : (toks.drop 9203).foldl (wstepR P sbR) s_9203 = (toks.drop 10107).foldl (wstepR P sbR) s_10107 :=
  (segR (by decide) r_9203_9238).trans <| (segR (by decide) r_9238_9266).trans <| (segR (by decide) r_9266_9297).trans <| (segR (by decide) r_9297_9326).trans <| (segR (by decide) r_9326_9356).trans <| (segR (by decide) r_9356_9386).trans <| (segR (by decide) r_9386_9414).trans <| (segR (by decide) r_9414_9447).trans <| (segR (by decide) r_9447_9474).trans <| (segR (by decide) r_9474_9505).trans <| (segR (by decide) r_9505_9534).trans <| (segR (by decide) r_9534_9564).trans <| (segR (by decide) r_9564_9594).trans <| (segR (by decide) r_9594_9625).trans <| (segR (by decide) r_9625_9652).trans <| (segR (by decide) r_9652_9682).trans <| (segR (by decide) r_9682_9712).trans <| (segR (by decide) r_9712_9746).trans <| (segR (by decide) r_9746_9776).trans <| (segR (by decide) r_9776_9806).trans <| (segR (by decide) r_9806_9838).trans <| (segR (by decide) r_9838_9867).trans <| (segR (by decide) r_9867_9895).trans <| (segR (by decide) r_9895_9926).trans <| (segR (by decide) r_9926_9956).trans <| (segR (by decide) r_9956_9987).trans <| (segR (by decide) r_9987_10015).trans <| (segR (by decide) r_10015_10046).trans <| (segR (by decide) r_10046_10076).trans <| segR (by decide) r_10076_10107

end PackLean.D44.Icoinico.KC
