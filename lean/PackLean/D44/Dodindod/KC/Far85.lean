-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f85 of the far segments 85 (v1.0.0 KR/Far85.lean), from the parts KR/Far85_q*.lean.
import PackLean.D44.Dodindod.KR.Far85_q0
import PackLean.D44.Dodindod.KR.Far85_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 79338 から歩 80254 まで（区間 30 本をつないだもの）。 -/
theorem f85 : (toks.drop 79338).foldl (wstepR P sbR) s_79338 = (toks.drop 80254).foldl (wstepR P sbR) s_80254 :=
  (segR (by decide) r_79338_79368).trans <| (segR (by decide) r_79368_79397).trans <| (segR (by decide) r_79397_79426).trans <| (segR (by decide) r_79426_79456).trans <| (segR (by decide) r_79456_79488).trans <| (segR (by decide) r_79488_79515).trans <| (segR (by decide) r_79515_79547).trans <| (segR (by decide) r_79547_79581).trans <| (segR (by decide) r_79581_79615).trans <| (segR (by decide) r_79615_79641).trans <| (segR (by decide) r_79641_79674).trans <| (segR (by decide) r_79674_79709).trans <| (segR (by decide) r_79709_79736).trans <| (segR (by decide) r_79736_79765).trans <| (segR (by decide) r_79765_79796).trans <| (segR (by decide) r_79796_79834).trans <| (segR (by decide) r_79834_79864).trans <| (segR (by decide) r_79864_79893).trans <| (segR (by decide) r_79893_79925).trans <| (segR (by decide) r_79925_79954).trans <| (segR (by decide) r_79954_79986).trans <| (segR (by decide) r_79986_80012).trans <| (segR (by decide) r_80012_80043).trans <| (segR (by decide) r_80043_80070).trans <| (segR (by decide) r_80070_80101).trans <| (segR (by decide) r_80101_80133).trans <| (segR (by decide) r_80133_80161).trans <| (segR (by decide) r_80161_80191).trans <| (segR (by decide) r_80191_80225).trans <| segR (by decide) r_80225_80254

end PackLean.D44.Dodindod.KC
