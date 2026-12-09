-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f61 of the far segments 61 (v1.0.0 KR/Far61.lean), from the parts KR/Far61_q*.lean.
import PackLean.D44.Dodindod.KR.Far61_q0
import PackLean.D44.Dodindod.KR.Far61_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 57581 から歩 58493 まで（区間 30 本をつないだもの）。 -/
theorem f61 : (toks.drop 57581).foldl (wstepR P sbR) s_57581 = (toks.drop 58493).foldl (wstepR P sbR) s_58493 :=
  (segR (by decide) r_57581_57611).trans <| (segR (by decide) r_57611_57640).trans <| (segR (by decide) r_57640_57671).trans <| (segR (by decide) r_57671_57702).trans <| (segR (by decide) r_57702_57734).trans <| (segR (by decide) r_57734_57764).trans <| (segR (by decide) r_57764_57801).trans <| (segR (by decide) r_57801_57829).trans <| (segR (by decide) r_57829_57858).trans <| (segR (by decide) r_57858_57887).trans <| (segR (by decide) r_57887_57918).trans <| (segR (by decide) r_57918_57950).trans <| (segR (by decide) r_57950_57980).trans <| (segR (by decide) r_57980_58014).trans <| (segR (by decide) r_58014_58042).trans <| (segR (by decide) r_58042_58074).trans <| (segR (by decide) r_58074_58103).trans <| (segR (by decide) r_58103_58134).trans <| (segR (by decide) r_58134_58164).trans <| (segR (by decide) r_58164_58192).trans <| (segR (by decide) r_58192_58224).trans <| (segR (by decide) r_58224_58254).trans <| (segR (by decide) r_58254_58282).trans <| (segR (by decide) r_58282_58314).trans <| (segR (by decide) r_58314_58341).trans <| (segR (by decide) r_58341_58376).trans <| (segR (by decide) r_58376_58403).trans <| (segR (by decide) r_58403_58431).trans <| (segR (by decide) r_58431_58462).trans <| segR (by decide) r_58462_58493

end PackLean.D44.Dodindod.KC
