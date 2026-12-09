-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f07 of the far segments 07 (v1.0.0 KR/Far07.lean), from the parts KR/Far07_q*.lean.
import PackLean.D44.Dodindod.KR.Far07_q0
import PackLean.D44.Dodindod.KR.Far07_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 6806 から歩 7706 まで（区間 30 本をつないだもの）。 -/
theorem f07 : (toks.drop 6806).foldl (wstepR P sbR) s_6806 = (toks.drop 7706).foldl (wstepR P sbR) s_7706 :=
  (segR (by decide) r_6806_6835).trans <| (segR (by decide) r_6835_6864).trans <| (segR (by decide) r_6864_6894).trans <| (segR (by decide) r_6894_6927).trans <| (segR (by decide) r_6927_6954).trans <| (segR (by decide) r_6954_6982).trans <| (segR (by decide) r_6982_7014).trans <| (segR (by decide) r_7014_7046).trans <| (segR (by decide) r_7046_7074).trans <| (segR (by decide) r_7074_7104).trans <| (segR (by decide) r_7104_7135).trans <| (segR (by decide) r_7135_7166).trans <| (segR (by decide) r_7166_7194).trans <| (segR (by decide) r_7194_7225).trans <| (segR (by decide) r_7225_7253).trans <| (segR (by decide) r_7253_7286).trans <| (segR (by decide) r_7286_7316).trans <| (segR (by decide) r_7316_7344).trans <| (segR (by decide) r_7344_7376).trans <| (segR (by decide) r_7376_7405).trans <| (segR (by decide) r_7405_7435).trans <| (segR (by decide) r_7435_7464).trans <| (segR (by decide) r_7464_7495).trans <| (segR (by decide) r_7495_7527).trans <| (segR (by decide) r_7527_7556).trans <| (segR (by decide) r_7556_7586).trans <| (segR (by decide) r_7586_7615).trans <| (segR (by decide) r_7615_7645).trans <| (segR (by decide) r_7645_7676).trans <| segR (by decide) r_7676_7706

end PackLean.D44.Dodindod.KC
