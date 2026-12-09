-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f103 of the far segments 103 (v1.0.0 KR/Far103.lean), from the parts KR/Far103_q*.lean.
import PackLean.D44.Cubindod.KR.Far103_q0
import PackLean.D44.Cubindod.KR.Far103_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 93367 から歩 94310 まで（区間 30 本をつないだもの）。 -/
theorem f103 : (toks.drop 93367).foldl (wstepR P sbR) s_93367 = (toks.drop 94310).foldl (wstepR P sbR) s_94310 :=
  (segR (by decide) r_93367_93396).trans <| (segR (by decide) r_93396_93427).trans <| (segR (by decide) r_93427_93456).trans <| (segR (by decide) r_93456_93484).trans <| (segR (by decide) r_93484_93511).trans <| (segR (by decide) r_93511_93546).trans <| (segR (by decide) r_93546_93579).trans <| (segR (by decide) r_93579_93606).trans <| (segR (by decide) r_93606_93637).trans <| (segR (by decide) r_93637_93665).trans <| (segR (by decide) r_93665_93692).trans <| (segR (by decide) r_93692_93723).trans <| (segR (by decide) r_93723_93748).trans <| (segR (by decide) r_93748_93786).trans <| (segR (by decide) r_93786_93816).trans <| (segR (by decide) r_93816_93843).trans <| (segR (by decide) r_93843_93870).trans <| (segR (by decide) r_93870_93901).trans <| (segR (by decide) r_93901_93931).trans <| (segR (by decide) r_93931_93962).trans <| (segR (by decide) r_93962_93988).trans <| (segR (by decide) r_93988_94018).trans <| (segR (by decide) r_94018_94052).trans <| (segR (by decide) r_94052_94082).trans <| (segR (by decide) r_94082_94120).trans <| (segR (by decide) r_94120_94155).trans <| (segR (by decide) r_94155_94195).trans <| (segR (by decide) r_94195_94229).trans <| (segR (by decide) r_94229_94267).trans <| segR (by decide) r_94267_94310

end PackLean.D44.Cubindod.KC
