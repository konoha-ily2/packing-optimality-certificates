-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f31 of the far segments 31 (v1.0.0 KR/Far31.lean), from the parts KR/Far31_q*.lean.
import PackLean.D44.Dodindod.KR.Far31_q0
import PackLean.D44.Dodindod.KR.Far31_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 29171 から歩 30072 まで（区間 30 本をつないだもの）。 -/
theorem f31 : (toks.drop 29171).foldl (wstepR P sbR) s_29171 = (toks.drop 30072).foldl (wstepR P sbR) s_30072 :=
  (segR (by decide) r_29171_29202).trans <| (segR (by decide) r_29202_29231).trans <| (segR (by decide) r_29231_29262).trans <| (segR (by decide) r_29262_29291).trans <| (segR (by decide) r_29291_29321).trans <| (segR (by decide) r_29321_29351).trans <| (segR (by decide) r_29351_29379).trans <| (segR (by decide) r_29379_29412).trans <| (segR (by decide) r_29412_29440).trans <| (segR (by decide) r_29440_29469).trans <| (segR (by decide) r_29469_29502).trans <| (segR (by decide) r_29502_29530).trans <| (segR (by decide) r_29530_29562).trans <| (segR (by decide) r_29562_29590).trans <| (segR (by decide) r_29590_29621).trans <| (segR (by decide) r_29621_29649).trans <| (segR (by decide) r_29649_29681).trans <| (segR (by decide) r_29681_29711).trans <| (segR (by decide) r_29711_29741).trans <| (segR (by decide) r_29741_29770).trans <| (segR (by decide) r_29770_29800).trans <| (segR (by decide) r_29800_29831).trans <| (segR (by decide) r_29831_29857).trans <| (segR (by decide) r_29857_29891).trans <| (segR (by decide) r_29891_29921).trans <| (segR (by decide) r_29921_29953).trans <| (segR (by decide) r_29953_29980).trans <| (segR (by decide) r_29980_30009).trans <| (segR (by decide) r_30009_30041).trans <| segR (by decide) r_30041_30072

end PackLean.D44.Dodindod.KC
