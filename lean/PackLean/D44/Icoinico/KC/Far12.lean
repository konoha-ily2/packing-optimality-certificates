-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f12 of the far segments 12 (v1.0.0 KR/Far12.lean), from the parts KR/Far12_q*.lean.
import PackLean.D44.Icoinico.KR.Far12_q0
import PackLean.D44.Icoinico.KR.Far12_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 11007 から歩 11903 まで（区間 30 本をつないだもの）。 -/
theorem f12 : (toks.drop 11007).foldl (wstepR P sbR) s_11007 = (toks.drop 11903).foldl (wstepR P sbR) s_11903 :=
  (segR (by decide) r_11007_11038).trans <| (segR (by decide) r_11038_11065).trans <| (segR (by decide) r_11065_11097).trans <| (segR (by decide) r_11097_11123).trans <| (segR (by decide) r_11123_11154).trans <| (segR (by decide) r_11154_11188).trans <| (segR (by decide) r_11188_11216).trans <| (segR (by decide) r_11216_11245).trans <| (segR (by decide) r_11245_11276).trans <| (segR (by decide) r_11276_11305).trans <| (segR (by decide) r_11305_11335).trans <| (segR (by decide) r_11335_11365).trans <| (segR (by decide) r_11365_11396).trans <| (segR (by decide) r_11396_11426).trans <| (segR (by decide) r_11426_11456).trans <| (segR (by decide) r_11456_11483).trans <| (segR (by decide) r_11483_11519).trans <| (segR (by decide) r_11519_11543).trans <| (segR (by decide) r_11543_11581).trans <| (segR (by decide) r_11581_11607).trans <| (segR (by decide) r_11607_11637).trans <| (segR (by decide) r_11637_11668).trans <| (segR (by decide) r_11668_11698).trans <| (segR (by decide) r_11698_11725).trans <| (segR (by decide) r_11725_11759).trans <| (segR (by decide) r_11759_11785).trans <| (segR (by decide) r_11785_11813).trans <| (segR (by decide) r_11813_11846).trans <| (segR (by decide) r_11846_11873).trans <| segR (by decide) r_11873_11903

end PackLean.D44.Icoinico.KC
