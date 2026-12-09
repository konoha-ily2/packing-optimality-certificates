-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f01 of the far segments 01 (v1.0.0 KR/Far01.lean), from the parts KR/Far01_q*.lean.
import PackLean.D44.Dodindod.KR.Far01_q0
import PackLean.D44.Dodindod.KR.Far01_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 1172 から歩 2088 まで（区間 30 本をつないだもの）。 -/
theorem f01 : (toks.drop 1172).foldl (wstepR P sbR) s_1172 = (toks.drop 2088).foldl (wstepR P sbR) s_2088 :=
  (segR (by decide) r_1172_1213).trans <| (segR (by decide) r_1213_1241).trans <| (segR (by decide) r_1241_1273).trans <| (segR (by decide) r_1273_1300).trans <| (segR (by decide) r_1300_1331).trans <| (segR (by decide) r_1331_1365).trans <| (segR (by decide) r_1365_1397).trans <| (segR (by decide) r_1397_1429).trans <| (segR (by decide) r_1429_1458).trans <| (segR (by decide) r_1458_1488).trans <| (segR (by decide) r_1488_1518).trans <| (segR (by decide) r_1518_1548).trans <| (segR (by decide) r_1548_1579).trans <| (segR (by decide) r_1579_1608).trans <| (segR (by decide) r_1608_1639).trans <| (segR (by decide) r_1639_1669).trans <| (segR (by decide) r_1669_1699).trans <| (segR (by decide) r_1699_1730).trans <| (segR (by decide) r_1730_1759).trans <| (segR (by decide) r_1759_1788).trans <| (segR (by decide) r_1788_1817).trans <| (segR (by decide) r_1817_1850).trans <| (segR (by decide) r_1850_1878).trans <| (segR (by decide) r_1878_1907).trans <| (segR (by decide) r_1907_1937).trans <| (segR (by decide) r_1937_1970).trans <| (segR (by decide) r_1970_1998).trans <| (segR (by decide) r_1998_2026).trans <| (segR (by decide) r_2026_2057).trans <| segR (by decide) r_2057_2088

end PackLean.D44.Dodindod.KC
