-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f69 of the far segments 69 (v1.0.0 KR/Far69.lean), from the parts KR/Far69_q*.lean.
import PackLean.D44.Icoinico.KR.Far69_q0
import PackLean.D44.Icoinico.KR.Far69_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 63024 から歩 63922 まで（区間 30 本をつないだもの）。 -/
theorem f69 : (toks.drop 63024).foldl (wstepR P sbR) s_63024 = (toks.drop 63922).foldl (wstepR P sbR) s_63922 :=
  (segR (by decide) r_63024_63056).trans <| (segR (by decide) r_63056_63083).trans <| (segR (by decide) r_63083_63112).trans <| (segR (by decide) r_63112_63143).trans <| (segR (by decide) r_63143_63173).trans <| (segR (by decide) r_63173_63205).trans <| (segR (by decide) r_63205_63235).trans <| (segR (by decide) r_63235_63262).trans <| (segR (by decide) r_63262_63293).trans <| (segR (by decide) r_63293_63325).trans <| (segR (by decide) r_63325_63355).trans <| (segR (by decide) r_63355_63382).trans <| (segR (by decide) r_63382_63416).trans <| (segR (by decide) r_63416_63444).trans <| (segR (by decide) r_63444_63475).trans <| (segR (by decide) r_63475_63505).trans <| (segR (by decide) r_63505_63534).trans <| (segR (by decide) r_63534_63562).trans <| (segR (by decide) r_63562_63596).trans <| (segR (by decide) r_63596_63623).trans <| (segR (by decide) r_63623_63652).trans <| (segR (by decide) r_63652_63684).trans <| (segR (by decide) r_63684_63712).trans <| (segR (by decide) r_63712_63740).trans <| (segR (by decide) r_63740_63772).trans <| (segR (by decide) r_63772_63800).trans <| (segR (by decide) r_63800_63829).trans <| (segR (by decide) r_63829_63861).trans <| (segR (by decide) r_63861_63887).trans <| segR (by decide) r_63887_63922

end PackLean.D44.Icoinico.KC
