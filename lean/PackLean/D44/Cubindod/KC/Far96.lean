-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f96 of the far segments 96 (v1.0.0 KR/Far96.lean), from the parts KR/Far96_q*.lean.
import PackLean.D44.Cubindod.KR.Far96_q0
import PackLean.D44.Cubindod.KR.Far96_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 86943 から歩 87864 まで（区間 30 本をつないだもの）。 -/
theorem f96 : (toks.drop 86943).foldl (wstepR P sbR) s_86943 = (toks.drop 87864).foldl (wstepR P sbR) s_87864 :=
  (segR (by decide) r_86943_86977).trans <| (segR (by decide) r_86977_87004).trans <| (segR (by decide) r_87004_87039).trans <| (segR (by decide) r_87039_87068).trans <| (segR (by decide) r_87068_87098).trans <| (segR (by decide) r_87098_87127).trans <| (segR (by decide) r_87127_87155).trans <| (segR (by decide) r_87155_87188).trans <| (segR (by decide) r_87188_87216).trans <| (segR (by decide) r_87216_87246).trans <| (segR (by decide) r_87246_87276).trans <| (segR (by decide) r_87276_87308).trans <| (segR (by decide) r_87308_87334).trans <| (segR (by decide) r_87334_87364).trans <| (segR (by decide) r_87364_87392).trans <| (segR (by decide) r_87392_87426).trans <| (segR (by decide) r_87426_87459).trans <| (segR (by decide) r_87459_87490).trans <| (segR (by decide) r_87490_87516).trans <| (segR (by decide) r_87516_87547).trans <| (segR (by decide) r_87547_87576).trans <| (segR (by decide) r_87576_87605).trans <| (segR (by decide) r_87605_87639).trans <| (segR (by decide) r_87639_87678).trans <| (segR (by decide) r_87678_87713).trans <| (segR (by decide) r_87713_87741).trans <| (segR (by decide) r_87741_87777).trans <| (segR (by decide) r_87777_87807).trans <| (segR (by decide) r_87807_87834).trans <| segR (by decide) r_87834_87864

end PackLean.D44.Cubindod.KC
