-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f90 of the far segments 90 (v1.0.0 KR/Far90.lean), from the parts KR/Far90_q*.lean.
import PackLean.D44.Dodindod.KR.Far90_q0
import PackLean.D44.Dodindod.KR.Far90_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 84098 から歩 85006 まで（区間 30 本をつないだもの）。 -/
theorem f90 : (toks.drop 84098).foldl (wstepR P sbR) s_84098 = (toks.drop 85006).foldl (wstepR P sbR) s_85006 :=
  (segR (by decide) r_84098_84134).trans <| (segR (by decide) r_84134_84163).trans <| (segR (by decide) r_84163_84195).trans <| (segR (by decide) r_84195_84223).trans <| (segR (by decide) r_84223_84255).trans <| (segR (by decide) r_84255_84283).trans <| (segR (by decide) r_84283_84314).trans <| (segR (by decide) r_84314_84344).trans <| (segR (by decide) r_84344_84372).trans <| (segR (by decide) r_84372_84403).trans <| (segR (by decide) r_84403_84433).trans <| (segR (by decide) r_84433_84463).trans <| (segR (by decide) r_84463_84494).trans <| (segR (by decide) r_84494_84524).trans <| (segR (by decide) r_84524_84551).trans <| (segR (by decide) r_84551_84584).trans <| (segR (by decide) r_84584_84614).trans <| (segR (by decide) r_84614_84643).trans <| (segR (by decide) r_84643_84674).trans <| (segR (by decide) r_84674_84704).trans <| (segR (by decide) r_84704_84734).trans <| (segR (by decide) r_84734_84765).trans <| (segR (by decide) r_84765_84794).trans <| (segR (by decide) r_84794_84823).trans <| (segR (by decide) r_84823_84855).trans <| (segR (by decide) r_84855_84884).trans <| (segR (by decide) r_84884_84914).trans <| (segR (by decide) r_84914_84945).trans <| (segR (by decide) r_84945_84972).trans <| segR (by decide) r_84972_85006

end PackLean.D44.Dodindod.KC
