-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f88 of the far segments 88 (v1.0.0 KR/Far88.lean), from the parts KR/Far88_q*.lean.
import PackLean.D44.Cubindod.KR.Far88_q0
import PackLean.D44.Cubindod.KR.Far88_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 79744 から歩 80643 まで（区間 30 本をつないだもの）。 -/
theorem f88 : (toks.drop 79744).foldl (wstepR P sbR) s_79744 = (toks.drop 80643).foldl (wstepR P sbR) s_80643 :=
  (segR (by decide) r_79744_79773).trans <| (segR (by decide) r_79773_79801).trans <| (segR (by decide) r_79801_79831).trans <| (segR (by decide) r_79831_79859).trans <| (segR (by decide) r_79859_79894).trans <| (segR (by decide) r_79894_79921).trans <| (segR (by decide) r_79921_79951).trans <| (segR (by decide) r_79951_79986).trans <| (segR (by decide) r_79986_80012).trans <| (segR (by decide) r_80012_80041).trans <| (segR (by decide) r_80041_80070).trans <| (segR (by decide) r_80070_80099).trans <| (segR (by decide) r_80099_80129).trans <| (segR (by decide) r_80129_80162).trans <| (segR (by decide) r_80162_80191).trans <| (segR (by decide) r_80191_80222).trans <| (segR (by decide) r_80222_80251).trans <| (segR (by decide) r_80251_80279).trans <| (segR (by decide) r_80279_80308).trans <| (segR (by decide) r_80308_80344).trans <| (segR (by decide) r_80344_80373).trans <| (segR (by decide) r_80373_80401).trans <| (segR (by decide) r_80401_80435).trans <| (segR (by decide) r_80435_80466).trans <| (segR (by decide) r_80466_80492).trans <| (segR (by decide) r_80492_80523).trans <| (segR (by decide) r_80523_80551).trans <| (segR (by decide) r_80551_80586).trans <| (segR (by decide) r_80586_80612).trans <| segR (by decide) r_80612_80643

end PackLean.D44.Cubindod.KC
