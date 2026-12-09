-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f39 of the far segments 39 (v1.0.0 KR/Far39.lean), from the parts KR/Far39_q*.lean.
import PackLean.D44.Icoinico.KR.Far39_q0
import PackLean.D44.Icoinico.KR.Far39_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 35308 から歩 36207 まで（区間 30 本をつないだもの）。 -/
theorem f39 : (toks.drop 35308).foldl (wstepR P sbR) s_35308 = (toks.drop 36207).foldl (wstepR P sbR) s_36207 :=
  (segR (by decide) r_35308_35337).trans <| (segR (by decide) r_35337_35370).trans <| (segR (by decide) r_35370_35400).trans <| (segR (by decide) r_35400_35425).trans <| (segR (by decide) r_35425_35454).trans <| (segR (by decide) r_35454_35490).trans <| (segR (by decide) r_35490_35517).trans <| (segR (by decide) r_35517_35548).trans <| (segR (by decide) r_35548_35575).trans <| (segR (by decide) r_35575_35605).trans <| (segR (by decide) r_35605_35637).trans <| (segR (by decide) r_35637_35668).trans <| (segR (by decide) r_35668_35698).trans <| (segR (by decide) r_35698_35726).trans <| (segR (by decide) r_35726_35754).trans <| (segR (by decide) r_35754_35787).trans <| (segR (by decide) r_35787_35817).trans <| (segR (by decide) r_35817_35849).trans <| (segR (by decide) r_35849_35876).trans <| (segR (by decide) r_35876_35905).trans <| (segR (by decide) r_35905_35936).trans <| (segR (by decide) r_35936_35966).trans <| (segR (by decide) r_35966_35997).trans <| (segR (by decide) r_35997_36026).trans <| (segR (by decide) r_36026_36056).trans <| (segR (by decide) r_36056_36086).trans <| (segR (by decide) r_36086_36116).trans <| (segR (by decide) r_36116_36146).trans <| (segR (by decide) r_36146_36173).trans <| segR (by decide) r_36173_36207

end PackLean.D44.Icoinico.KC
