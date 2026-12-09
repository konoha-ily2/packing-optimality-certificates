-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f80 of the far segments 80 (v1.0.0 KR/Far80.lean), from the parts KR/Far80_q*.lean.
import PackLean.D44.Dodindod.KR.Far80_q0
import PackLean.D44.Dodindod.KR.Far80_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 74727 から歩 75736 まで（区間 30 本をつないだもの）。 -/
theorem f80 : (toks.drop 74727).foldl (wstepR P sbR) s_74727 = (toks.drop 75736).foldl (wstepR P sbR) s_75736 :=
  (segR (by decide) r_74727_74759).trans <| (segR (by decide) r_74759_74786).trans <| (segR (by decide) r_74786_74816).trans <| (segR (by decide) r_74816_74851).trans <| (segR (by decide) r_74851_74883).trans <| (segR (by decide) r_74883_74912).trans <| (segR (by decide) r_74912_74946).trans <| (segR (by decide) r_74946_74979).trans <| (segR (by decide) r_74979_75007).trans <| (segR (by decide) r_75007_75037).trans <| (segR (by decide) r_75037_75079).trans <| (segR (by decide) r_75079_75113).trans <| (segR (by decide) r_75113_75152).trans <| (segR (by decide) r_75152_75184).trans <| (segR (by decide) r_75184_75220).trans <| (segR (by decide) r_75220_75279).trans <| (segR (by decide) r_75279_75321).trans <| (segR (by decide) r_75321_75359).trans <| (segR (by decide) r_75359_75396).trans <| (segR (by decide) r_75396_75436).trans <| (segR (by decide) r_75436_75466).trans <| (segR (by decide) r_75466_75496).trans <| (segR (by decide) r_75496_75526).trans <| (segR (by decide) r_75526_75555).trans <| (segR (by decide) r_75555_75585).trans <| (segR (by decide) r_75585_75615).trans <| (segR (by decide) r_75615_75646).trans <| (segR (by decide) r_75646_75674).trans <| (segR (by decide) r_75674_75707).trans <| segR (by decide) r_75707_75736

end PackLean.D44.Dodindod.KC
