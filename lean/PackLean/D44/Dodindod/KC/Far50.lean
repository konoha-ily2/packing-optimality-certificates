-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f50 of the far segments 50 (v1.0.0 KR/Far50.lean), from the parts KR/Far50_q*.lean.
import PackLean.D44.Dodindod.KR.Far50_q0
import PackLean.D44.Dodindod.KR.Far50_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 47206 から歩 48118 まで（区間 30 本をつないだもの）。 -/
theorem f50 : (toks.drop 47206).foldl (wstepR P sbR) s_47206 = (toks.drop 48118).foldl (wstepR P sbR) s_48118 :=
  (segR (by decide) r_47206_47234).trans <| (segR (by decide) r_47234_47266).trans <| (segR (by decide) r_47266_47297).trans <| (segR (by decide) r_47297_47325).trans <| (segR (by decide) r_47325_47359).trans <| (segR (by decide) r_47359_47383).trans <| (segR (by decide) r_47383_47413).trans <| (segR (by decide) r_47413_47454).trans <| (segR (by decide) r_47454_47480).trans <| (segR (by decide) r_47480_47508).trans <| (segR (by decide) r_47508_47538).trans <| (segR (by decide) r_47538_47584).trans <| (segR (by decide) r_47584_47612).trans <| (segR (by decide) r_47612_47643).trans <| (segR (by decide) r_47643_47672).trans <| (segR (by decide) r_47672_47700).trans <| (segR (by decide) r_47700_47732).trans <| (segR (by decide) r_47732_47760).trans <| (segR (by decide) r_47760_47786).trans <| (segR (by decide) r_47786_47818).trans <| (segR (by decide) r_47818_47845).trans <| (segR (by decide) r_47845_47877).trans <| (segR (by decide) r_47877_47906).trans <| (segR (by decide) r_47906_47942).trans <| (segR (by decide) r_47942_47972).trans <| (segR (by decide) r_47972_48003).trans <| (segR (by decide) r_48003_48030).trans <| (segR (by decide) r_48030_48063).trans <| (segR (by decide) r_48063_48092).trans <| segR (by decide) r_48092_48118

end PackLean.D44.Dodindod.KC
