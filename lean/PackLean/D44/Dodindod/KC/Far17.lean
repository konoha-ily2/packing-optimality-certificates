-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f17 of the far segments 17 (v1.0.0 KR/Far17.lean), from the parts KR/Far17_q*.lean.
import PackLean.D44.Dodindod.KR.Far17_q0
import PackLean.D44.Dodindod.KR.Far17_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 16167 から歩 17065 まで（区間 30 本をつないだもの）。 -/
theorem f17 : (toks.drop 16167).foldl (wstepR P sbR) s_16167 = (toks.drop 17065).foldl (wstepR P sbR) s_17065 :=
  (segR (by decide) r_16167_16198).trans <| (segR (by decide) r_16198_16228).trans <| (segR (by decide) r_16228_16257).trans <| (segR (by decide) r_16257_16289).trans <| (segR (by decide) r_16289_16319).trans <| (segR (by decide) r_16319_16347).trans <| (segR (by decide) r_16347_16377).trans <| (segR (by decide) r_16377_16407).trans <| (segR (by decide) r_16407_16436).trans <| (segR (by decide) r_16436_16469).trans <| (segR (by decide) r_16469_16498).trans <| (segR (by decide) r_16498_16528).trans <| (segR (by decide) r_16528_16559).trans <| (segR (by decide) r_16559_16589).trans <| (segR (by decide) r_16589_16619).trans <| (segR (by decide) r_16619_16647).trans <| (segR (by decide) r_16647_16676).trans <| (segR (by decide) r_16676_16704).trans <| (segR (by decide) r_16704_16737).trans <| (segR (by decide) r_16737_16767).trans <| (segR (by decide) r_16767_16796).trans <| (segR (by decide) r_16796_16826).trans <| (segR (by decide) r_16826_16859).trans <| (segR (by decide) r_16859_16887).trans <| (segR (by decide) r_16887_16917).trans <| (segR (by decide) r_16917_16946).trans <| (segR (by decide) r_16946_16979).trans <| (segR (by decide) r_16979_17007).trans <| (segR (by decide) r_17007_17039).trans <| segR (by decide) r_17039_17065

end PackLean.D44.Dodindod.KC
