-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f45 of the far segments 45 (v1.0.0 KR/Far45.lean), from the parts KR/Far45_q*.lean.
import PackLean.D44.Dodindod.KR.Far45_q0
import PackLean.D44.Dodindod.KR.Far45_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 42707 から歩 43609 まで（区間 30 本をつないだもの）。 -/
theorem f45 : (toks.drop 42707).foldl (wstepR P sbR) s_42707 = (toks.drop 43609).foldl (wstepR P sbR) s_43609 :=
  (segR (by decide) r_42707_42735).trans <| (segR (by decide) r_42735_42766).trans <| (segR (by decide) r_42766_42798).trans <| (segR (by decide) r_42798_42827).trans <| (segR (by decide) r_42827_42858).trans <| (segR (by decide) r_42858_42886).trans <| (segR (by decide) r_42886_42917).trans <| (segR (by decide) r_42917_42946).trans <| (segR (by decide) r_42946_42977).trans <| (segR (by decide) r_42977_43006).trans <| (segR (by decide) r_43006_43037).trans <| (segR (by decide) r_43037_43064).trans <| (segR (by decide) r_43064_43095).trans <| (segR (by decide) r_43095_43122).trans <| (segR (by decide) r_43122_43155).trans <| (segR (by decide) r_43155_43183).trans <| (segR (by decide) r_43183_43215).trans <| (segR (by decide) r_43215_43250).trans <| (segR (by decide) r_43250_43279).trans <| (segR (by decide) r_43279_43309).trans <| (segR (by decide) r_43309_43339).trans <| (segR (by decide) r_43339_43366).trans <| (segR (by decide) r_43366_43399).trans <| (segR (by decide) r_43399_43431).trans <| (segR (by decide) r_43431_43460).trans <| (segR (by decide) r_43460_43491).trans <| (segR (by decide) r_43491_43521).trans <| (segR (by decide) r_43521_43549).trans <| (segR (by decide) r_43549_43577).trans <| segR (by decide) r_43577_43609

end PackLean.D44.Dodindod.KC
