-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f13 of the far segments 13 (v1.0.0 KR/Far13.lean), from the parts KR/Far13_q*.lean.
import PackLean.D44.Icoinico.KR.Far13_q0
import PackLean.D44.Icoinico.KR.Far13_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 11903 から歩 12804 まで（区間 30 本をつないだもの）。 -/
theorem f13 : (toks.drop 11903).foldl (wstepR P sbR) s_11903 = (toks.drop 12804).foldl (wstepR P sbR) s_12804 :=
  (segR (by decide) r_11903_11936).trans <| (segR (by decide) r_11936_11963).trans <| (segR (by decide) r_11963_11995).trans <| (segR (by decide) r_11995_12025).trans <| (segR (by decide) r_12025_12053).trans <| (segR (by decide) r_12053_12087).trans <| (segR (by decide) r_12087_12114).trans <| (segR (by decide) r_12114_12145).trans <| (segR (by decide) r_12145_12176).trans <| (segR (by decide) r_12176_12203).trans <| (segR (by decide) r_12203_12233).trans <| (segR (by decide) r_12233_12261).trans <| (segR (by decide) r_12261_12297).trans <| (segR (by decide) r_12297_12326).trans <| (segR (by decide) r_12326_12356).trans <| (segR (by decide) r_12356_12385).trans <| (segR (by decide) r_12385_12419).trans <| (segR (by decide) r_12419_12447).trans <| (segR (by decide) r_12447_12477).trans <| (segR (by decide) r_12477_12505).trans <| (segR (by decide) r_12505_12535).trans <| (segR (by decide) r_12535_12563).trans <| (segR (by decide) r_12563_12597).trans <| (segR (by decide) r_12597_12628).trans <| (segR (by decide) r_12628_12656).trans <| (segR (by decide) r_12656_12684).trans <| (segR (by decide) r_12684_12713).trans <| (segR (by decide) r_12713_12745).trans <| (segR (by decide) r_12745_12775).trans <| segR (by decide) r_12775_12804

end PackLean.D44.Icoinico.KC
