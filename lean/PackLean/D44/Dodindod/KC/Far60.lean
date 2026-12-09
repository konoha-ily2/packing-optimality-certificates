-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f60 of the far segments 60 (v1.0.0 KR/Far60.lean), from the parts KR/Far60_q*.lean.
import PackLean.D44.Dodindod.KR.Far60_q0
import PackLean.D44.Dodindod.KR.Far60_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 56636 から歩 57581 まで（区間 30 本をつないだもの）。 -/
theorem f60 : (toks.drop 56636).foldl (wstepR P sbR) s_56636 = (toks.drop 57581).foldl (wstepR P sbR) s_57581 :=
  (segR (by decide) r_56636_56670).trans <| (segR (by decide) r_56670_56713).trans <| (segR (by decide) r_56713_56748).trans <| (segR (by decide) r_56748_56781).trans <| (segR (by decide) r_56781_56816).trans <| (segR (by decide) r_56816_56861).trans <| (segR (by decide) r_56861_56890).trans <| (segR (by decide) r_56890_56921).trans <| (segR (by decide) r_56921_56948).trans <| (segR (by decide) r_56948_56980).trans <| (segR (by decide) r_56980_57010).trans <| (segR (by decide) r_57010_57040).trans <| (segR (by decide) r_57040_57069).trans <| (segR (by decide) r_57069_57100).trans <| (segR (by decide) r_57100_57130).trans <| (segR (by decide) r_57130_57161).trans <| (segR (by decide) r_57161_57190).trans <| (segR (by decide) r_57190_57220).trans <| (segR (by decide) r_57220_57249).trans <| (segR (by decide) r_57249_57280).trans <| (segR (by decide) r_57280_57312).trans <| (segR (by decide) r_57312_57340).trans <| (segR (by decide) r_57340_57370).trans <| (segR (by decide) r_57370_57399).trans <| (segR (by decide) r_57399_57429).trans <| (segR (by decide) r_57429_57459).trans <| (segR (by decide) r_57459_57492).trans <| (segR (by decide) r_57492_57521).trans <| (segR (by decide) r_57521_57551).trans <| segR (by decide) r_57551_57581

end PackLean.D44.Dodindod.KC
