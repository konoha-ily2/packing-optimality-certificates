-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f09 of the far segments 09 (v1.0.0 KR/Far09.lean), from the parts KR/Far09_q*.lean.
import PackLean.D44.Icoinico.KR.Far09_q0
import PackLean.D44.Icoinico.KR.Far09_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 8305 から歩 9203 まで（区間 30 本をつないだもの）。 -/
theorem f09 : (toks.drop 8305).foldl (wstepR P sbR) s_8305 = (toks.drop 9203).foldl (wstepR P sbR) s_9203 :=
  (segR (by decide) r_8305_8336).trans <| (segR (by decide) r_8336_8364).trans <| (segR (by decide) r_8364_8397).trans <| (segR (by decide) r_8397_8425).trans <| (segR (by decide) r_8425_8457).trans <| (segR (by decide) r_8457_8486).trans <| (segR (by decide) r_8486_8518).trans <| (segR (by decide) r_8518_8546).trans <| (segR (by decide) r_8546_8580).trans <| (segR (by decide) r_8580_8607).trans <| (segR (by decide) r_8607_8635).trans <| (segR (by decide) r_8635_8665).trans <| (segR (by decide) r_8665_8696).trans <| (segR (by decide) r_8696_8725).trans <| (segR (by decide) r_8725_8755).trans <| (segR (by decide) r_8755_8782).trans <| (segR (by decide) r_8782_8817).trans <| (segR (by decide) r_8817_8843).trans <| (segR (by decide) r_8843_8873).trans <| (segR (by decide) r_8873_8906).trans <| (segR (by decide) r_8906_8935).trans <| (segR (by decide) r_8935_8964).trans <| (segR (by decide) r_8964_8998).trans <| (segR (by decide) r_8998_9027).trans <| (segR (by decide) r_9027_9057).trans <| (segR (by decide) r_9057_9084).trans <| (segR (by decide) r_9084_9114).trans <| (segR (by decide) r_9114_9144).trans <| (segR (by decide) r_9144_9176).trans <| segR (by decide) r_9176_9203

end PackLean.D44.Icoinico.KC
