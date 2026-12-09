-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f74 of the far segments 74 (v1.0.0 KR/Far74.lean), from the parts KR/Far74_q*.lean.
import PackLean.D44.Dodindod.KR.Far74_q0
import PackLean.D44.Dodindod.KR.Far74_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 69326 から歩 70232 まで（区間 30 本をつないだもの）。 -/
theorem f74 : (toks.drop 69326).foldl (wstepR P sbR) s_69326 = (toks.drop 70232).foldl (wstepR P sbR) s_70232 :=
  (segR (by decide) r_69326_69364).trans <| (segR (by decide) r_69364_69391).trans <| (segR (by decide) r_69391_69423).trans <| (segR (by decide) r_69423_69448).trans <| (segR (by decide) r_69448_69479).trans <| (segR (by decide) r_69479_69511).trans <| (segR (by decide) r_69511_69536).trans <| (segR (by decide) r_69536_69568).trans <| (segR (by decide) r_69568_69596).trans <| (segR (by decide) r_69596_69626).trans <| (segR (by decide) r_69626_69662).trans <| (segR (by decide) r_69662_69692).trans <| (segR (by decide) r_69692_69722).trans <| (segR (by decide) r_69722_69753).trans <| (segR (by decide) r_69753_69783).trans <| (segR (by decide) r_69783_69812).trans <| (segR (by decide) r_69812_69840).trans <| (segR (by decide) r_69840_69873).trans <| (segR (by decide) r_69873_69903).trans <| (segR (by decide) r_69903_69932).trans <| (segR (by decide) r_69932_69962).trans <| (segR (by decide) r_69962_69992).trans <| (segR (by decide) r_69992_70023).trans <| (segR (by decide) r_70023_70053).trans <| (segR (by decide) r_70053_70081).trans <| (segR (by decide) r_70081_70112).trans <| (segR (by decide) r_70112_70140).trans <| (segR (by decide) r_70140_70171).trans <| (segR (by decide) r_70171_70200).trans <| segR (by decide) r_70200_70232

end PackLean.D44.Dodindod.KC
