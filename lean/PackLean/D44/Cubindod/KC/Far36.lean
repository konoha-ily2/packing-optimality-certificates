-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f36 of the far segments 36 (v1.0.0 KR/Far36.lean), from the parts KR/Far36_q*.lean.
import PackLean.D44.Cubindod.KR.Far36_q0
import PackLean.D44.Cubindod.KR.Far36_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 32681 から歩 33580 まで（区間 30 本をつないだもの）。 -/
theorem f36 : (toks.drop 32681).foldl (wstepR P sbR) s_32681 = (toks.drop 33580).foldl (wstepR P sbR) s_33580 :=
  (segR (by decide) r_32681_32708).trans <| (segR (by decide) r_32708_32740).trans <| (segR (by decide) r_32740_32768).trans <| (segR (by decide) r_32768_32800).trans <| (segR (by decide) r_32800_32829).trans <| (segR (by decide) r_32829_32862).trans <| (segR (by decide) r_32862_32890).trans <| (segR (by decide) r_32890_32924).trans <| (segR (by decide) r_32924_32952).trans <| (segR (by decide) r_32952_32981).trans <| (segR (by decide) r_32981_33011).trans <| (segR (by decide) r_33011_33037).trans <| (segR (by decide) r_33037_33074).trans <| (segR (by decide) r_33074_33101).trans <| (segR (by decide) r_33101_33131).trans <| (segR (by decide) r_33131_33161).trans <| (segR (by decide) r_33161_33190).trans <| (segR (by decide) r_33190_33218).trans <| (segR (by decide) r_33218_33250).trans <| (segR (by decide) r_33250_33281).trans <| (segR (by decide) r_33281_33311).trans <| (segR (by decide) r_33311_33340).trans <| (segR (by decide) r_33340_33372).trans <| (segR (by decide) r_33372_33403).trans <| (segR (by decide) r_33403_33431).trans <| (segR (by decide) r_33431_33461).trans <| (segR (by decide) r_33461_33494).trans <| (segR (by decide) r_33494_33522).trans <| (segR (by decide) r_33522_33552).trans <| segR (by decide) r_33552_33580

end PackLean.D44.Cubindod.KC
