-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f95 of the far segments 95 (v1.0.0 KR/Far95.lean), from the parts KR/Far95_q*.lean.
import PackLean.D44.Cubindod.KR.Far95_q0
import PackLean.D44.Cubindod.KR.Far95_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 86036 から歩 86943 まで（区間 30 本をつないだもの）。 -/
theorem f95 : (toks.drop 86036).foldl (wstepR P sbR) s_86036 = (toks.drop 86943).foldl (wstepR P sbR) s_86943 :=
  (segR (by decide) r_86036_86065).trans <| (segR (by decide) r_86065_86094).trans <| (segR (by decide) r_86094_86123).trans <| (segR (by decide) r_86123_86152).trans <| (segR (by decide) r_86152_86187).trans <| (segR (by decide) r_86187_86217).trans <| (segR (by decide) r_86217_86245).trans <| (segR (by decide) r_86245_86276).trans <| (segR (by decide) r_86276_86305).trans <| (segR (by decide) r_86305_86335).trans <| (segR (by decide) r_86335_86366).trans <| (segR (by decide) r_86366_86396).trans <| (segR (by decide) r_86396_86426).trans <| (segR (by decide) r_86426_86456).trans <| (segR (by decide) r_86456_86485).trans <| (segR (by decide) r_86485_86514).trans <| (segR (by decide) r_86514_86544).trans <| (segR (by decide) r_86544_86578).trans <| (segR (by decide) r_86578_86608).trans <| (segR (by decide) r_86608_86635).trans <| (segR (by decide) r_86635_86665).trans <| (segR (by decide) r_86665_86693).trans <| (segR (by decide) r_86693_86723).trans <| (segR (by decide) r_86723_86759).trans <| (segR (by decide) r_86759_86786).trans <| (segR (by decide) r_86786_86817).trans <| (segR (by decide) r_86817_86848).trans <| (segR (by decide) r_86848_86884).trans <| (segR (by decide) r_86884_86913).trans <| segR (by decide) r_86913_86943

end PackLean.D44.Cubindod.KC
