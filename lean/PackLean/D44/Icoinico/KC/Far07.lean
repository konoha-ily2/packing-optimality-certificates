-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f07 of the far segments 07 (v1.0.0 KR/Far07.lean), from the parts KR/Far07_q*.lean.
import PackLean.D44.Icoinico.KR.Far07_q0
import PackLean.D44.Icoinico.KR.Far07_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 6506 から歩 7407 まで（区間 30 本をつないだもの）。 -/
theorem f07 : (toks.drop 6506).foldl (wstepR P sbR) s_6506 = (toks.drop 7407).foldl (wstepR P sbR) s_7407 :=
  (segR (by decide) r_6506_6537).trans <| (segR (by decide) r_6537_6568).trans <| (segR (by decide) r_6568_6599).trans <| (segR (by decide) r_6599_6627).trans <| (segR (by decide) r_6627_6657).trans <| (segR (by decide) r_6657_6687).trans <| (segR (by decide) r_6687_6717).trans <| (segR (by decide) r_6717_6744).trans <| (segR (by decide) r_6744_6778).trans <| (segR (by decide) r_6778_6807).trans <| (segR (by decide) r_6807_6835).trans <| (segR (by decide) r_6835_6868).trans <| (segR (by decide) r_6868_6897).trans <| (segR (by decide) r_6897_6927).trans <| (segR (by decide) r_6927_6955).trans <| (segR (by decide) r_6955_6985).trans <| (segR (by decide) r_6985_7019).trans <| (segR (by decide) r_7019_7047).trans <| (segR (by decide) r_7047_7078).trans <| (segR (by decide) r_7078_7106).trans <| (segR (by decide) r_7106_7138).trans <| (segR (by decide) r_7138_7166).trans <| (segR (by decide) r_7166_7196).trans <| (segR (by decide) r_7196_7227).trans <| (segR (by decide) r_7227_7257).trans <| (segR (by decide) r_7257_7287).trans <| (segR (by decide) r_7287_7318).trans <| (segR (by decide) r_7318_7345).trans <| (segR (by decide) r_7345_7374).trans <| segR (by decide) r_7374_7407

end PackLean.D44.Icoinico.KC
