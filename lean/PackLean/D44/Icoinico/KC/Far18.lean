-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f18 of the far segments 18 (v1.0.0 KR/Far18.lean), from the parts KR/Far18_q*.lean.
import PackLean.D44.Icoinico.KR.Far18_q0
import PackLean.D44.Icoinico.KR.Far18_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 16405 から歩 17304 まで（区間 30 本をつないだもの）。 -/
theorem f18 : (toks.drop 16405).foldl (wstepR P sbR) s_16405 = (toks.drop 17304).foldl (wstepR P sbR) s_17304 :=
  (segR (by decide) r_16405_16434).trans <| (segR (by decide) r_16434_16465).trans <| (segR (by decide) r_16465_16494).trans <| (segR (by decide) r_16494_16522).trans <| (segR (by decide) r_16522_16560).trans <| (segR (by decide) r_16560_16588).trans <| (segR (by decide) r_16588_16616).trans <| (segR (by decide) r_16616_16645).trans <| (segR (by decide) r_16645_16678).trans <| (segR (by decide) r_16678_16707).trans <| (segR (by decide) r_16707_16735).trans <| (segR (by decide) r_16735_16769).trans <| (segR (by decide) r_16769_16797).trans <| (segR (by decide) r_16797_16825).trans <| (segR (by decide) r_16825_16854).trans <| (segR (by decide) r_16854_16887).trans <| (segR (by decide) r_16887_16913).trans <| (segR (by decide) r_16913_16942).trans <| (segR (by decide) r_16942_16977).trans <| (segR (by decide) r_16977_17004).trans <| (segR (by decide) r_17004_17033).trans <| (segR (by decide) r_17033_17061).trans <| (segR (by decide) r_17061_17094).trans <| (segR (by decide) r_17094_17122).trans <| (segR (by decide) r_17122_17155).trans <| (segR (by decide) r_17155_17186).trans <| (segR (by decide) r_17186_17214).trans <| (segR (by decide) r_17214_17243).trans <| (segR (by decide) r_17243_17274).trans <| segR (by decide) r_17274_17304

end PackLean.D44.Icoinico.KC
