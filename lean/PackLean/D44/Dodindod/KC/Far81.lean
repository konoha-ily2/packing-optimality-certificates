-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f81 of the far segments 81 (v1.0.0 KR/Far81.lean), from the parts KR/Far81_q*.lean.
import PackLean.D44.Dodindod.KR.Far81_q0
import PackLean.D44.Dodindod.KR.Far81_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 75736 から歩 76639 まで（区間 30 本をつないだもの）。 -/
theorem f81 : (toks.drop 75736).foldl (wstepR P sbR) s_75736 = (toks.drop 76639).foldl (wstepR P sbR) s_76639 :=
  (segR (by decide) r_75736_75767).trans <| (segR (by decide) r_75767_75798).trans <| (segR (by decide) r_75798_75825).trans <| (segR (by decide) r_75825_75857).trans <| (segR (by decide) r_75857_75887).trans <| (segR (by decide) r_75887_75916).trans <| (segR (by decide) r_75916_75946).trans <| (segR (by decide) r_75946_75976).trans <| (segR (by decide) r_75976_76006).trans <| (segR (by decide) r_76006_76035).trans <| (segR (by decide) r_76035_76067).trans <| (segR (by decide) r_76067_76096).trans <| (segR (by decide) r_76096_76127).trans <| (segR (by decide) r_76127_76156).trans <| (segR (by decide) r_76156_76187).trans <| (segR (by decide) r_76187_76217).trans <| (segR (by decide) r_76217_76248).trans <| (segR (by decide) r_76248_76276).trans <| (segR (by decide) r_76276_76307).trans <| (segR (by decide) r_76307_76337).trans <| (segR (by decide) r_76337_76368).trans <| (segR (by decide) r_76368_76397).trans <| (segR (by decide) r_76397_76427).trans <| (segR (by decide) r_76427_76457).trans <| (segR (by decide) r_76457_76486).trans <| (segR (by decide) r_76486_76517).trans <| (segR (by decide) r_76517_76547).trans <| (segR (by decide) r_76547_76576).trans <| (segR (by decide) r_76576_76608).trans <| segR (by decide) r_76608_76639

end PackLean.D44.Dodindod.KC
