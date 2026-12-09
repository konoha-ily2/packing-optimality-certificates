-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f29 of the far segments 29 (v1.0.0 KR/Far29.lean), from the parts KR/Far29_q*.lean.
import PackLean.D44.Cubindod.KR.Far29_q0
import PackLean.D44.Cubindod.KR.Far29_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 26364 から歩 27268 まで（区間 30 本をつないだもの）。 -/
theorem f29 : (toks.drop 26364).foldl (wstepR P sbR) s_26364 = (toks.drop 27268).foldl (wstepR P sbR) s_27268 :=
  (segR (by decide) r_26364_26396).trans <| (segR (by decide) r_26396_26426).trans <| (segR (by decide) r_26426_26455).trans <| (segR (by decide) r_26455_26486).trans <| (segR (by decide) r_26486_26514).trans <| (segR (by decide) r_26514_26545).trans <| (segR (by decide) r_26545_26577).trans <| (segR (by decide) r_26577_26605).trans <| (segR (by decide) r_26605_26634).trans <| (segR (by decide) r_26634_26667).trans <| (segR (by decide) r_26667_26696).trans <| (segR (by decide) r_26696_26728).trans <| (segR (by decide) r_26728_26756).trans <| (segR (by decide) r_26756_26788).trans <| (segR (by decide) r_26788_26817).trans <| (segR (by decide) r_26817_26849).trans <| (segR (by decide) r_26849_26876).trans <| (segR (by decide) r_26876_26906).trans <| (segR (by decide) r_26906_26939).trans <| (segR (by decide) r_26939_26968).trans <| (segR (by decide) r_26968_26999).trans <| (segR (by decide) r_26999_27029).trans <| (segR (by decide) r_27029_27058).trans <| (segR (by decide) r_27058_27087).trans <| (segR (by decide) r_27087_27113).trans <| (segR (by decide) r_27113_27150).trans <| (segR (by decide) r_27150_27179).trans <| (segR (by decide) r_27179_27210).trans <| (segR (by decide) r_27210_27237).trans <| segR (by decide) r_27237_27268

end PackLean.D44.Cubindod.KC
