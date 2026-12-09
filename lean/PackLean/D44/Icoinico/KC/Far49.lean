-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f49 of the far segments 49 (v1.0.0 KR/Far49.lean), from the parts KR/Far49_q*.lean.
import PackLean.D44.Icoinico.KR.Far49_q0
import PackLean.D44.Icoinico.KR.Far49_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 44651 から歩 45556 まで（区間 30 本をつないだもの）。 -/
theorem f49 : (toks.drop 44651).foldl (wstepR P sbR) s_44651 = (toks.drop 45556).foldl (wstepR P sbR) s_45556 :=
  (segR (by decide) r_44651_44685).trans <| (segR (by decide) r_44685_44716).trans <| (segR (by decide) r_44716_44746).trans <| (segR (by decide) r_44746_44773).trans <| (segR (by decide) r_44773_44803).trans <| (segR (by decide) r_44803_44833).trans <| (segR (by decide) r_44833_44860).trans <| (segR (by decide) r_44860_44891).trans <| (segR (by decide) r_44891_44924).trans <| (segR (by decide) r_44924_44951).trans <| (segR (by decide) r_44951_44985).trans <| (segR (by decide) r_44985_45014).trans <| (segR (by decide) r_45014_45043).trans <| (segR (by decide) r_45043_45073).trans <| (segR (by decide) r_45073_45102).trans <| (segR (by decide) r_45102_45132).trans <| (segR (by decide) r_45132_45166).trans <| (segR (by decide) r_45166_45197).trans <| (segR (by decide) r_45197_45226).trans <| (segR (by decide) r_45226_45255).trans <| (segR (by decide) r_45255_45284).trans <| (segR (by decide) r_45284_45314).trans <| (segR (by decide) r_45314_45344).trans <| (segR (by decide) r_45344_45372).trans <| (segR (by decide) r_45372_45403).trans <| (segR (by decide) r_45403_45434).trans <| (segR (by decide) r_45434_45467).trans <| (segR (by decide) r_45467_45495).trans <| (segR (by decide) r_45495_45526).trans <| segR (by decide) r_45526_45556

end PackLean.D44.Icoinico.KC
