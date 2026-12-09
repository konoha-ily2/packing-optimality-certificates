-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f87 of the far segments 87 (v1.0.0 KR/Far87.lean), from the parts KR/Far87_q*.lean.
import PackLean.D44.Dodindod.KR.Far87_q0
import PackLean.D44.Dodindod.KR.Far87_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 81205 から歩 82190 まで（区間 30 本をつないだもの）。 -/
theorem f87 : (toks.drop 81205).foldl (wstepR P sbR) s_81205 = (toks.drop 82190).foldl (wstepR P sbR) s_82190 :=
  (segR (by decide) r_81205_81234).trans <| (segR (by decide) r_81234_81266).trans <| (segR (by decide) r_81266_81291).trans <| (segR (by decide) r_81291_81325).trans <| (segR (by decide) r_81325_81350).trans <| (segR (by decide) r_81350_81386).trans <| (segR (by decide) r_81386_81428).trans <| (segR (by decide) r_81428_81476).trans <| (segR (by decide) r_81476_81511).trans <| (segR (by decide) r_81511_81542).trans <| (segR (by decide) r_81542_81571).trans <| (segR (by decide) r_81571_81604).trans <| (segR (by decide) r_81604_81635).trans <| (segR (by decide) r_81635_81675).trans <| (segR (by decide) r_81675_81720).trans <| (segR (by decide) r_81720_81750).trans <| (segR (by decide) r_81750_81776).trans <| (segR (by decide) r_81776_81806).trans <| (segR (by decide) r_81806_81840).trans <| (segR (by decide) r_81840_81867).trans <| (segR (by decide) r_81867_81898).trans <| (segR (by decide) r_81898_81927).trans <| (segR (by decide) r_81927_81958).trans <| (segR (by decide) r_81958_81984).trans <| (segR (by decide) r_81984_82017).trans <| (segR (by decide) r_82017_82048).trans <| (segR (by decide) r_82048_82080).trans <| (segR (by decide) r_82080_82115).trans <| (segR (by decide) r_82115_82143).trans <| segR (by decide) r_82143_82190

end PackLean.D44.Dodindod.KC
