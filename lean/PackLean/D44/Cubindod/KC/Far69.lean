-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f69 of the far segments 69 (v1.0.0 KR/Far69.lean), from the parts KR/Far69_q*.lean.
import PackLean.D44.Cubindod.KR.Far69_q0
import PackLean.D44.Cubindod.KR.Far69_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 62668 から歩 63568 まで（区間 30 本をつないだもの）。 -/
theorem f69 : (toks.drop 62668).foldl (wstepR P sbR) s_62668 = (toks.drop 63568).foldl (wstepR P sbR) s_63568 :=
  (segR (by decide) r_62668_62700).trans <| (segR (by decide) r_62700_62731).trans <| (segR (by decide) r_62731_62758).trans <| (segR (by decide) r_62758_62790).trans <| (segR (by decide) r_62790_62820).trans <| (segR (by decide) r_62820_62848).trans <| (segR (by decide) r_62848_62880).trans <| (segR (by decide) r_62880_62908).trans <| (segR (by decide) r_62908_62939).trans <| (segR (by decide) r_62939_62971).trans <| (segR (by decide) r_62971_63001).trans <| (segR (by decide) r_63001_63029).trans <| (segR (by decide) r_63029_63058).trans <| (segR (by decide) r_63058_63089).trans <| (segR (by decide) r_63089_63118).trans <| (segR (by decide) r_63118_63151).trans <| (segR (by decide) r_63151_63179).trans <| (segR (by decide) r_63179_63209).trans <| (segR (by decide) r_63209_63236).trans <| (segR (by decide) r_63236_63267).trans <| (segR (by decide) r_63267_63300).trans <| (segR (by decide) r_63300_63330).trans <| (segR (by decide) r_63330_63357).trans <| (segR (by decide) r_63357_63385).trans <| (segR (by decide) r_63385_63420).trans <| (segR (by decide) r_63420_63449).trans <| (segR (by decide) r_63449_63481).trans <| (segR (by decide) r_63481_63509).trans <| (segR (by decide) r_63509_63541).trans <| segR (by decide) r_63541_63568

end PackLean.D44.Cubindod.KC
