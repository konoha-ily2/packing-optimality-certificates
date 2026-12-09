-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f72 of the far segments 72 (v1.0.0 KR/Far72.lean), from the parts KR/Far72_q*.lean.
import PackLean.D44.Icoinico.KR.Far72_q0
import PackLean.D44.Icoinico.KR.Far72_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 65718 から歩 66616 まで（区間 30 本をつないだもの）。 -/
theorem f72 : (toks.drop 65718).foldl (wstepR P sbR) s_65718 = (toks.drop 66616).foldl (wstepR P sbR) s_66616 :=
  (segR (by decide) r_65718_65751).trans <| (segR (by decide) r_65751_65781).trans <| (segR (by decide) r_65781_65809).trans <| (segR (by decide) r_65809_65842).trans <| (segR (by decide) r_65842_65872).trans <| (segR (by decide) r_65872_65900).trans <| (segR (by decide) r_65900_65928).trans <| (segR (by decide) r_65928_65955).trans <| (segR (by decide) r_65955_65993).trans <| (segR (by decide) r_65993_66022).trans <| (segR (by decide) r_66022_66049).trans <| (segR (by decide) r_66049_66077).trans <| (segR (by decide) r_66077_66115).trans <| (segR (by decide) r_66115_66143).trans <| (segR (by decide) r_66143_66171).trans <| (segR (by decide) r_66171_66201).trans <| (segR (by decide) r_66201_66232).trans <| (segR (by decide) r_66232_66260).trans <| (segR (by decide) r_66260_66291).trans <| (segR (by decide) r_66291_66318).trans <| (segR (by decide) r_66318_66349).trans <| (segR (by decide) r_66349_66380).trans <| (segR (by decide) r_66380_66411).trans <| (segR (by decide) r_66411_66437).trans <| (segR (by decide) r_66437_66469).trans <| (segR (by decide) r_66469_66498).trans <| (segR (by decide) r_66498_66530).trans <| (segR (by decide) r_66530_66557).trans <| (segR (by decide) r_66557_66590).trans <| segR (by decide) r_66590_66616

end PackLean.D44.Icoinico.KC
