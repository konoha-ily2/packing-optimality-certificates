-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f15 of the far segments 15 (v1.0.0 KR/Far15.lean), from the parts KR/Far15_q*.lean.
import PackLean.D44.Icoinico.KR.Far15_q0
import PackLean.D44.Icoinico.KR.Far15_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 13703 から歩 14605 まで（区間 30 本をつないだもの）。 -/
theorem f15 : (toks.drop 13703).foldl (wstepR P sbR) s_13703 = (toks.drop 14605).foldl (wstepR P sbR) s_14605 :=
  (segR (by decide) r_13703_13734).trans <| (segR (by decide) r_13734_13763).trans <| (segR (by decide) r_13763_13795).trans <| (segR (by decide) r_13795_13826).trans <| (segR (by decide) r_13826_13856).trans <| (segR (by decide) r_13856_13884).trans <| (segR (by decide) r_13884_13914).trans <| (segR (by decide) r_13914_13944).trans <| (segR (by decide) r_13944_13974).trans <| (segR (by decide) r_13974_14003).trans <| (segR (by decide) r_14003_14035).trans <| (segR (by decide) r_14035_14062).trans <| (segR (by decide) r_14062_14096).trans <| (segR (by decide) r_14096_14123).trans <| (segR (by decide) r_14123_14152).trans <| (segR (by decide) r_14152_14185).trans <| (segR (by decide) r_14185_14216).trans <| (segR (by decide) r_14216_14246).trans <| (segR (by decide) r_14246_14273).trans <| (segR (by decide) r_14273_14307).trans <| (segR (by decide) r_14307_14336).trans <| (segR (by decide) r_14336_14365).trans <| (segR (by decide) r_14365_14397).trans <| (segR (by decide) r_14397_14426).trans <| (segR (by decide) r_14426_14457).trans <| (segR (by decide) r_14457_14487).trans <| (segR (by decide) r_14487_14516).trans <| (segR (by decide) r_14516_14548).trans <| (segR (by decide) r_14548_14577).trans <| segR (by decide) r_14577_14605

end PackLean.D44.Icoinico.KC
