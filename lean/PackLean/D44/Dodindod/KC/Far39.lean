-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f39 of the far segments 39 (v1.0.0 KR/Far39.lean), from the parts KR/Far39_q*.lean.
import PackLean.D44.Dodindod.KR.Far39_q0
import PackLean.D44.Dodindod.KR.Far39_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 37120 から歩 38184 まで（区間 30 本をつないだもの）。 -/
theorem f39 : (toks.drop 37120).foldl (wstepR P sbR) s_37120 = (toks.drop 38184).foldl (wstepR P sbR) s_38184 :=
  (segR (by decide) r_37120_37165).trans <| (segR (by decide) r_37165_37204).trans <| (segR (by decide) r_37204_37231).trans <| (segR (by decide) r_37231_37262).trans <| (segR (by decide) r_37262_37294).trans <| (segR (by decide) r_37294_37331).trans <| (segR (by decide) r_37331_37365).trans <| (segR (by decide) r_37365_37421).trans <| (segR (by decide) r_37421_37453).trans <| (segR (by decide) r_37453_37483).trans <| (segR (by decide) r_37483_37512).trans <| (segR (by decide) r_37512_37546).trans <| (segR (by decide) r_37546_37580).trans <| (segR (by decide) r_37580_37608).trans <| (segR (by decide) r_37608_37639).trans <| (segR (by decide) r_37639_37668).trans <| (segR (by decide) r_37668_37704).trans <| (segR (by decide) r_37704_37748).trans <| (segR (by decide) r_37748_37788).trans <| (segR (by decide) r_37788_37817).trans <| (segR (by decide) r_37817_37851).trans <| (segR (by decide) r_37851_37887).trans <| (segR (by decide) r_37887_37925).trans <| (segR (by decide) r_37925_37985).trans <| (segR (by decide) r_37985_38018).trans <| (segR (by decide) r_38018_38050).trans <| (segR (by decide) r_38050_38080).trans <| (segR (by decide) r_38080_38116).trans <| (segR (by decide) r_38116_38146).trans <| segR (by decide) r_38146_38184

end PackLean.D44.Dodindod.KC
