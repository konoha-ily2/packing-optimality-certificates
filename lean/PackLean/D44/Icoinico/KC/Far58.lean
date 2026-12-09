-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f58 of the far segments 58 (v1.0.0 KR/Far58.lean), from the parts KR/Far58_q*.lean.
import PackLean.D44.Icoinico.KR.Far58_q0
import PackLean.D44.Icoinico.KR.Far58_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 52990 から歩 53981 まで（区間 30 本をつないだもの）。 -/
theorem f58 : (toks.drop 52990).foldl (wstepR P sbR) s_52990 = (toks.drop 53981).foldl (wstepR P sbR) s_53981 :=
  (segR (by decide) r_52990_53018).trans <| (segR (by decide) r_53018_53045).trans <| (segR (by decide) r_53045_53078).trans <| (segR (by decide) r_53078_53106).trans <| (segR (by decide) r_53106_53137).trans <| (segR (by decide) r_53137_53164).trans <| (segR (by decide) r_53164_53201).trans <| (segR (by decide) r_53201_53234).trans <| (segR (by decide) r_53234_53263).trans <| (segR (by decide) r_53263_53288).trans <| (segR (by decide) r_53288_53318).trans <| (segR (by decide) r_53318_53346).trans <| (segR (by decide) r_53346_53376).trans <| (segR (by decide) r_53376_53404).trans <| (segR (by decide) r_53404_53435).trans <| (segR (by decide) r_53435_53464).trans <| (segR (by decide) r_53464_53501).trans <| (segR (by decide) r_53501_53534).trans <| (segR (by decide) r_53534_53574).trans <| (segR (by decide) r_53574_53600).trans <| (segR (by decide) r_53600_53637).trans <| (segR (by decide) r_53637_53675).trans <| (segR (by decide) r_53675_53733).trans <| (segR (by decide) r_53733_53779).trans <| (segR (by decide) r_53779_53818).trans <| (segR (by decide) r_53818_53847).trans <| (segR (by decide) r_53847_53880).trans <| (segR (by decide) r_53880_53917).trans <| (segR (by decide) r_53917_53947).trans <| segR (by decide) r_53947_53981

end PackLean.D44.Icoinico.KC
