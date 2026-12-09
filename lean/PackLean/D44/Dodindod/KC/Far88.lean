-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f88 of the far segments 88 (v1.0.0 KR/Far88.lean), from the parts KR/Far88_q*.lean.
import PackLean.D44.Dodindod.KR.Far88_q0
import PackLean.D44.Dodindod.KR.Far88_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 82190 から歩 83164 まで（区間 30 本をつないだもの）。 -/
theorem f88 : (toks.drop 82190).foldl (wstepR P sbR) s_82190 = (toks.drop 83164).foldl (wstepR P sbR) s_83164 :=
  (segR (by decide) r_82190_82247).trans <| (segR (by decide) r_82247_82291).trans <| (segR (by decide) r_82291_82324).trans <| (segR (by decide) r_82324_82354).trans <| (segR (by decide) r_82354_82383).trans <| (segR (by decide) r_82383_82415).trans <| (segR (by decide) r_82415_82451).trans <| (segR (by decide) r_82451_82479).trans <| (segR (by decide) r_82479_82510).trans <| (segR (by decide) r_82510_82539).trans <| (segR (by decide) r_82539_82570).trans <| (segR (by decide) r_82570_82602).trans <| (segR (by decide) r_82602_82631).trans <| (segR (by decide) r_82631_82661).trans <| (segR (by decide) r_82661_82690).trans <| (segR (by decide) r_82690_82721).trans <| (segR (by decide) r_82721_82755).trans <| (segR (by decide) r_82755_82793).trans <| (segR (by decide) r_82793_82829).trans <| (segR (by decide) r_82829_82857).trans <| (segR (by decide) r_82857_82887).trans <| (segR (by decide) r_82887_82917).trans <| (segR (by decide) r_82917_82947).trans <| (segR (by decide) r_82947_82979).trans <| (segR (by decide) r_82979_83013).trans <| (segR (by decide) r_83013_83045).trans <| (segR (by decide) r_83045_83076).trans <| (segR (by decide) r_83076_83106).trans <| (segR (by decide) r_83106_83136).trans <| segR (by decide) r_83136_83164

end PackLean.D44.Dodindod.KC
