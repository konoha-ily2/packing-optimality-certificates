-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f79 of the far segments 79 (v1.0.0 KR/Far79.lean), from the parts KR/Far79_q*.lean.
import PackLean.D44.Dodindod.KR.Far79_q0
import PackLean.D44.Dodindod.KR.Far79_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 73833 から歩 74727 まで（区間 30 本をつないだもの）。 -/
theorem f79 : (toks.drop 73833).foldl (wstepR P sbR) s_73833 = (toks.drop 74727).foldl (wstepR P sbR) s_74727 :=
  (segR (by decide) r_73833_73866).trans <| (segR (by decide) r_73866_73893).trans <| (segR (by decide) r_73893_73920).trans <| (segR (by decide) r_73920_73950).trans <| (segR (by decide) r_73950_73982).trans <| (segR (by decide) r_73982_74014).trans <| (segR (by decide) r_74014_74041).trans <| (segR (by decide) r_74041_74070).trans <| (segR (by decide) r_74070_74099).trans <| (segR (by decide) r_74099_74130).trans <| (segR (by decide) r_74130_74160).trans <| (segR (by decide) r_74160_74186).trans <| (segR (by decide) r_74186_74222).trans <| (segR (by decide) r_74222_74252).trans <| (segR (by decide) r_74252_74281).trans <| (segR (by decide) r_74281_74309).trans <| (segR (by decide) r_74309_74340).trans <| (segR (by decide) r_74340_74369).trans <| (segR (by decide) r_74369_74403).trans <| (segR (by decide) r_74403_74428).trans <| (segR (by decide) r_74428_74457).trans <| (segR (by decide) r_74457_74487).trans <| (segR (by decide) r_74487_74522).trans <| (segR (by decide) r_74522_74552).trans <| (segR (by decide) r_74552_74579).trans <| (segR (by decide) r_74579_74612).trans <| (segR (by decide) r_74612_74637).trans <| (segR (by decide) r_74637_74668).trans <| (segR (by decide) r_74668_74696).trans <| segR (by decide) r_74696_74727

end PackLean.D44.Dodindod.KC
