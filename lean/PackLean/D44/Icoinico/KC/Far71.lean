-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f71 of the far segments 71 (v1.0.0 KR/Far71.lean), from the parts KR/Far71_q*.lean.
import PackLean.D44.Icoinico.KR.Far71_q0
import PackLean.D44.Icoinico.KR.Far71_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 64822 から歩 65718 まで（区間 30 本をつないだもの）。 -/
theorem f71 : (toks.drop 64822).foldl (wstepR P sbR) s_64822 = (toks.drop 65718).foldl (wstepR P sbR) s_65718 :=
  (segR (by decide) r_64822_64850).trans <| (segR (by decide) r_64850_64882).trans <| (segR (by decide) r_64882_64914).trans <| (segR (by decide) r_64914_64945).trans <| (segR (by decide) r_64945_64974).trans <| (segR (by decide) r_64974_65003).trans <| (segR (by decide) r_65003_65032).trans <| (segR (by decide) r_65032_65062).trans <| (segR (by decide) r_65062_65092).trans <| (segR (by decide) r_65092_65120).trans <| (segR (by decide) r_65120_65148).trans <| (segR (by decide) r_65148_65181).trans <| (segR (by decide) r_65181_65211).trans <| (segR (by decide) r_65211_65239).trans <| (segR (by decide) r_65239_65273).trans <| (segR (by decide) r_65273_65303).trans <| (segR (by decide) r_65303_65329).trans <| (segR (by decide) r_65329_65362).trans <| (segR (by decide) r_65362_65391).trans <| (segR (by decide) r_65391_65421).trans <| (segR (by decide) r_65421_65449).trans <| (segR (by decide) r_65449_65480).trans <| (segR (by decide) r_65480_65511).trans <| (segR (by decide) r_65511_65540).trans <| (segR (by decide) r_65540_65569).trans <| (segR (by decide) r_65569_65601).trans <| (segR (by decide) r_65601_65631).trans <| (segR (by decide) r_65631_65662).trans <| (segR (by decide) r_65662_65687).trans <| segR (by decide) r_65687_65718

end PackLean.D44.Icoinico.KC
