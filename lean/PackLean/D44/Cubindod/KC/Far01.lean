-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f01 of the far segments 01 (v1.0.0 KR/Far01.lean), from the parts KR/Far01_q*.lean.
import PackLean.D44.Cubindod.KR.Far01_q0
import PackLean.D44.Cubindod.KR.Far01_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 998 から歩 1898 まで（区間 30 本をつないだもの）。 -/
theorem f01 : (toks.drop 998).foldl (wstepR P sbR) s_998 = (toks.drop 1898).foldl (wstepR P sbR) s_1898 :=
  (segR (by decide) r_998_1023).trans <| (segR (by decide) r_1023_1054).trans <| (segR (by decide) r_1054_1087).trans <| (segR (by decide) r_1087_1115).trans <| (segR (by decide) r_1115_1143).trans <| (segR (by decide) r_1143_1173).trans <| (segR (by decide) r_1173_1204).trans <| (segR (by decide) r_1204_1233).trans <| (segR (by decide) r_1233_1264).trans <| (segR (by decide) r_1264_1294).trans <| (segR (by decide) r_1294_1324).trans <| (segR (by decide) r_1324_1358).trans <| (segR (by decide) r_1358_1388).trans <| (segR (by decide) r_1388_1420).trans <| (segR (by decide) r_1420_1449).trans <| (segR (by decide) r_1449_1478).trans <| (segR (by decide) r_1478_1511).trans <| (segR (by decide) r_1511_1543).trans <| (segR (by decide) r_1543_1569).trans <| (segR (by decide) r_1569_1599).trans <| (segR (by decide) r_1599_1629).trans <| (segR (by decide) r_1629_1656).trans <| (segR (by decide) r_1656_1688).trans <| (segR (by decide) r_1688_1719).trans <| (segR (by decide) r_1719_1748).trans <| (segR (by decide) r_1748_1779).trans <| (segR (by decide) r_1779_1808).trans <| (segR (by decide) r_1808_1837).trans <| (segR (by decide) r_1837_1869).trans <| segR (by decide) r_1869_1898

end PackLean.D44.Cubindod.KC
