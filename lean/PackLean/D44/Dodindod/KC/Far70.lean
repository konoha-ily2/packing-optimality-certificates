-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f70 of the far segments 70 (v1.0.0 KR/Far70.lean), from the parts KR/Far70_q*.lean.
import PackLean.D44.Dodindod.KR.Far70_q0
import PackLean.D44.Dodindod.KR.Far70_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 65733 から歩 66630 まで（区間 30 本をつないだもの）。 -/
theorem f70 : (toks.drop 65733).foldl (wstepR P sbR) s_65733 = (toks.drop 66630).foldl (wstepR P sbR) s_66630 :=
  (segR (by decide) r_65733_65762).trans <| (segR (by decide) r_65762_65792).trans <| (segR (by decide) r_65792_65820).trans <| (segR (by decide) r_65820_65852).trans <| (segR (by decide) r_65852_65879).trans <| (segR (by decide) r_65879_65909).trans <| (segR (by decide) r_65909_65941).trans <| (segR (by decide) r_65941_65966).trans <| (segR (by decide) r_65966_66001).trans <| (segR (by decide) r_66001_66031).trans <| (segR (by decide) r_66031_66059).trans <| (segR (by decide) r_66059_66091).trans <| (segR (by decide) r_66091_66120).trans <| (segR (by decide) r_66120_66154).trans <| (segR (by decide) r_66154_66180).trans <| (segR (by decide) r_66180_66212).trans <| (segR (by decide) r_66212_66238).trans <| (segR (by decide) r_66238_66268).trans <| (segR (by decide) r_66268_66297).trans <| (segR (by decide) r_66297_66331).trans <| (segR (by decide) r_66331_66358).trans <| (segR (by decide) r_66358_66388).trans <| (segR (by decide) r_66388_66419).trans <| (segR (by decide) r_66419_66448).trans <| (segR (by decide) r_66448_66478).trans <| (segR (by decide) r_66478_66509).trans <| (segR (by decide) r_66509_66538).trans <| (segR (by decide) r_66538_66568).trans <| (segR (by decide) r_66568_66597).trans <| segR (by decide) r_66597_66630

end PackLean.D44.Dodindod.KC
