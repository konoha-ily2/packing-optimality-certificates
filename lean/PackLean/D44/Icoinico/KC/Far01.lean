-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f01 of the far segments 01 (v1.0.0 KR/Far01.lean), from the parts KR/Far01_q*.lean.
import PackLean.D44.Icoinico.KR.Far01_q0
import PackLean.D44.Icoinico.KR.Far01_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 1038 から歩 1937 まで（区間 30 本をつないだもの）。 -/
theorem f01 : (toks.drop 1038).foldl (wstepR P sbR) s_1038 = (toks.drop 1937).foldl (wstepR P sbR) s_1937 :=
  (segR (by decide) r_1038_1068).trans <| (segR (by decide) r_1068_1098).trans <| (segR (by decide) r_1098_1127).trans <| (segR (by decide) r_1127_1159).trans <| (segR (by decide) r_1159_1190).trans <| (segR (by decide) r_1190_1220).trans <| (segR (by decide) r_1220_1249).trans <| (segR (by decide) r_1249_1280).trans <| (segR (by decide) r_1280_1308).trans <| (segR (by decide) r_1308_1339).trans <| (segR (by decide) r_1339_1370).trans <| (segR (by decide) r_1370_1397).trans <| (segR (by decide) r_1397_1428).trans <| (segR (by decide) r_1428_1458).trans <| (segR (by decide) r_1458_1489).trans <| (segR (by decide) r_1489_1518).trans <| (segR (by decide) r_1518_1547).trans <| (segR (by decide) r_1547_1578).trans <| (segR (by decide) r_1578_1609).trans <| (segR (by decide) r_1609_1640).trans <| (segR (by decide) r_1640_1670).trans <| (segR (by decide) r_1670_1698).trans <| (segR (by decide) r_1698_1729).trans <| (segR (by decide) r_1729_1758).trans <| (segR (by decide) r_1758_1787).trans <| (segR (by decide) r_1787_1818).trans <| (segR (by decide) r_1818_1848).trans <| (segR (by decide) r_1848_1879).trans <| (segR (by decide) r_1879_1908).trans <| segR (by decide) r_1908_1937

end PackLean.D44.Icoinico.KC
