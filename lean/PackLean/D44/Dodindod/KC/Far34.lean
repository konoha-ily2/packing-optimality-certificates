-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f34 of the far segments 34 (v1.0.0 KR/Far34.lean), from the parts KR/Far34_q*.lean.
import PackLean.D44.Dodindod.KR.Far34_q0
import PackLean.D44.Dodindod.KR.Far34_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 32102 から歩 33019 まで（区間 30 本をつないだもの）。 -/
theorem f34 : (toks.drop 32102).foldl (wstepR P sbR) s_32102 = (toks.drop 33019).foldl (wstepR P sbR) s_33019 :=
  (segR (by decide) r_32102_32131).trans <| (segR (by decide) r_32131_32163).trans <| (segR (by decide) r_32163_32194).trans <| (segR (by decide) r_32194_32221).trans <| (segR (by decide) r_32221_32253).trans <| (segR (by decide) r_32253_32281).trans <| (segR (by decide) r_32281_32314).trans <| (segR (by decide) r_32314_32341).trans <| (segR (by decide) r_32341_32371).trans <| (segR (by decide) r_32371_32398).trans <| (segR (by decide) r_32398_32432).trans <| (segR (by decide) r_32432_32461).trans <| (segR (by decide) r_32461_32492).trans <| (segR (by decide) r_32492_32520).trans <| (segR (by decide) r_32520_32550).trans <| (segR (by decide) r_32550_32583).trans <| (segR (by decide) r_32583_32612).trans <| (segR (by decide) r_32612_32646).trans <| (segR (by decide) r_32646_32672).trans <| (segR (by decide) r_32672_32711).trans <| (segR (by decide) r_32711_32743).trans <| (segR (by decide) r_32743_32781).trans <| (segR (by decide) r_32781_32812).trans <| (segR (by decide) r_32812_32841).trans <| (segR (by decide) r_32841_32869).trans <| (segR (by decide) r_32869_32901).trans <| (segR (by decide) r_32901_32930).trans <| (segR (by decide) r_32930_32958).trans <| (segR (by decide) r_32958_32991).trans <| segR (by decide) r_32991_33019

end PackLean.D44.Dodindod.KC
