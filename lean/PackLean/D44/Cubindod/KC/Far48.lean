-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f48 of the far segments 48 (v1.0.0 KR/Far48.lean), from the parts KR/Far48_q*.lean.
import PackLean.D44.Cubindod.KR.Far48_q0
import PackLean.D44.Cubindod.KR.Far48_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 43736 から歩 44639 まで（区間 30 本をつないだもの）。 -/
theorem f48 : (toks.drop 43736).foldl (wstepR P sbR) s_43736 = (toks.drop 44639).foldl (wstepR P sbR) s_44639 :=
  (segR (by decide) r_43736_43764).trans <| (segR (by decide) r_43764_43798).trans <| (segR (by decide) r_43798_43825).trans <| (segR (by decide) r_43825_43855).trans <| (segR (by decide) r_43855_43884).trans <| (segR (by decide) r_43884_43917).trans <| (segR (by decide) r_43917_43946).trans <| (segR (by decide) r_43946_43975).trans <| (segR (by decide) r_43975_44004).trans <| (segR (by decide) r_44004_44036).trans <| (segR (by decide) r_44036_44064).trans <| (segR (by decide) r_44064_44098).trans <| (segR (by decide) r_44098_44129).trans <| (segR (by decide) r_44129_44156).trans <| (segR (by decide) r_44156_44186).trans <| (segR (by decide) r_44186_44217).trans <| (segR (by decide) r_44217_44248).trans <| (segR (by decide) r_44248_44279).trans <| (segR (by decide) r_44279_44306).trans <| (segR (by decide) r_44306_44334).trans <| (segR (by decide) r_44334_44365).trans <| (segR (by decide) r_44365_44396).trans <| (segR (by decide) r_44396_44424).trans <| (segR (by decide) r_44424_44458).trans <| (segR (by decide) r_44458_44490).trans <| (segR (by decide) r_44490_44516).trans <| (segR (by decide) r_44516_44546).trans <| (segR (by decide) r_44546_44579).trans <| (segR (by decide) r_44579_44611).trans <| segR (by decide) r_44611_44639

end PackLean.D44.Cubindod.KC
