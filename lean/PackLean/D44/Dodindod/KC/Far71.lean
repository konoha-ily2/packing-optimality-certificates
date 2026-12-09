-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f71 of the far segments 71 (v1.0.0 KR/Far71.lean), from the parts KR/Far71_q*.lean.
import PackLean.D44.Dodindod.KR.Far71_q0
import PackLean.D44.Dodindod.KR.Far71_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 66630 から歩 67531 まで（区間 30 本をつないだもの）。 -/
theorem f71 : (toks.drop 66630).foldl (wstepR P sbR) s_66630 = (toks.drop 67531).foldl (wstepR P sbR) s_67531 :=
  (segR (by decide) r_66630_66661).trans <| (segR (by decide) r_66661_66690).trans <| (segR (by decide) r_66690_66721).trans <| (segR (by decide) r_66721_66751).trans <| (segR (by decide) r_66751_66781).trans <| (segR (by decide) r_66781_66810).trans <| (segR (by decide) r_66810_66839).trans <| (segR (by decide) r_66839_66869).trans <| (segR (by decide) r_66869_66901).trans <| (segR (by decide) r_66901_66931).trans <| (segR (by decide) r_66931_66958).trans <| (segR (by decide) r_66958_66989).trans <| (segR (by decide) r_66989_67019).trans <| (segR (by decide) r_67019_67051).trans <| (segR (by decide) r_67051_67080).trans <| (segR (by decide) r_67080_67111).trans <| (segR (by decide) r_67111_67142).trans <| (segR (by decide) r_67142_67167).trans <| (segR (by decide) r_67167_67201).trans <| (segR (by decide) r_67201_67229).trans <| (segR (by decide) r_67229_67259).trans <| (segR (by decide) r_67259_67291).trans <| (segR (by decide) r_67291_67319).trans <| (segR (by decide) r_67319_67351).trans <| (segR (by decide) r_67351_67381).trans <| (segR (by decide) r_67381_67411).trans <| (segR (by decide) r_67411_67439).trans <| (segR (by decide) r_67439_67470).trans <| (segR (by decide) r_67470_67500).trans <| segR (by decide) r_67500_67531

end PackLean.D44.Dodindod.KC
