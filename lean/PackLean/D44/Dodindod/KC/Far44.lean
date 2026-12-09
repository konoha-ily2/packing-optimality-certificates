-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f44 of the far segments 44 (v1.0.0 KR/Far44.lean), from the parts KR/Far44_q*.lean.
import PackLean.D44.Dodindod.KR.Far44_q0
import PackLean.D44.Dodindod.KR.Far44_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 41807 から歩 42707 まで（区間 30 本をつないだもの）。 -/
theorem f44 : (toks.drop 41807).foldl (wstepR P sbR) s_41807 = (toks.drop 42707).foldl (wstepR P sbR) s_42707 :=
  (segR (by decide) r_41807_41837).trans <| (segR (by decide) r_41837_41869).trans <| (segR (by decide) r_41869_41894).trans <| (segR (by decide) r_41894_41928).trans <| (segR (by decide) r_41928_41955).trans <| (segR (by decide) r_41955_41985).trans <| (segR (by decide) r_41985_42017).trans <| (segR (by decide) r_42017_42046).trans <| (segR (by decide) r_42046_42077).trans <| (segR (by decide) r_42077_42106).trans <| (segR (by decide) r_42106_42136).trans <| (segR (by decide) r_42136_42169).trans <| (segR (by decide) r_42169_42197).trans <| (segR (by decide) r_42197_42227).trans <| (segR (by decide) r_42227_42258).trans <| (segR (by decide) r_42258_42290).trans <| (segR (by decide) r_42290_42316).trans <| (segR (by decide) r_42316_42349).trans <| (segR (by decide) r_42349_42378).trans <| (segR (by decide) r_42378_42406).trans <| (segR (by decide) r_42406_42434).trans <| (segR (by decide) r_42434_42468).trans <| (segR (by decide) r_42468_42498).trans <| (segR (by decide) r_42498_42525).trans <| (segR (by decide) r_42525_42556).trans <| (segR (by decide) r_42556_42588).trans <| (segR (by decide) r_42588_42614).trans <| (segR (by decide) r_42614_42645).trans <| (segR (by decide) r_42645_42677).trans <| segR (by decide) r_42677_42707

end PackLean.D44.Dodindod.KC
