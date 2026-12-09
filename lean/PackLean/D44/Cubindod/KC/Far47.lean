-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f47 of the far segments 47 (v1.0.0 KR/Far47.lean), from the parts KR/Far47_q*.lean.
import PackLean.D44.Cubindod.KR.Far47_q0
import PackLean.D44.Cubindod.KR.Far47_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 42835 から歩 43736 まで（区間 30 本をつないだもの）。 -/
theorem f47 : (toks.drop 42835).foldl (wstepR P sbR) s_42835 = (toks.drop 43736).foldl (wstepR P sbR) s_43736 :=
  (segR (by decide) r_42835_42864).trans <| (segR (by decide) r_42864_42897).trans <| (segR (by decide) r_42897_42924).trans <| (segR (by decide) r_42924_42954).trans <| (segR (by decide) r_42954_42983).trans <| (segR (by decide) r_42983_43013).trans <| (segR (by decide) r_43013_43047).trans <| (segR (by decide) r_43047_43076).trans <| (segR (by decide) r_43076_43106).trans <| (segR (by decide) r_43106_43136).trans <| (segR (by decide) r_43136_43165).trans <| (segR (by decide) r_43165_43194).trans <| (segR (by decide) r_43194_43223).trans <| (segR (by decide) r_43223_43255).trans <| (segR (by decide) r_43255_43283).trans <| (segR (by decide) r_43283_43313).trans <| (segR (by decide) r_43313_43343).trans <| (segR (by decide) r_43343_43375).trans <| (segR (by decide) r_43375_43405).trans <| (segR (by decide) r_43405_43437).trans <| (segR (by decide) r_43437_43465).trans <| (segR (by decide) r_43465_43497).trans <| (segR (by decide) r_43497_43528).trans <| (segR (by decide) r_43528_43559).trans <| (segR (by decide) r_43559_43588).trans <| (segR (by decide) r_43588_43616).trans <| (segR (by decide) r_43616_43644).trans <| (segR (by decide) r_43644_43677).trans <| (segR (by decide) r_43677_43706).trans <| segR (by decide) r_43706_43736

end PackLean.D44.Cubindod.KC
