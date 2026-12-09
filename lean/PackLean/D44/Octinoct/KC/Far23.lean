-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f23 of the far segments 23 (v1.0.0 KR/Far23.lean), from the parts KR/Far23_q*.lean.
import PackLean.D44.Octinoct.KR.Far23_q0
import PackLean.D44.Octinoct.KR.Far23_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 21180 から歩 22164 まで（区間 30 本をつないだもの）。 -/
theorem f23 : (toks.drop 21180).foldl (wstepR P sbR) s_21180 = (toks.drop 22164).foldl (wstepR P sbR) s_22164 :=
  (segR (by decide) r_21180_21214).trans <| (segR (by decide) r_21214_21259).trans <| (segR (by decide) r_21259_21312).trans <| (segR (by decide) r_21312_21347).trans <| (segR (by decide) r_21347_21379).trans <| (segR (by decide) r_21379_21407).trans <| (segR (by decide) r_21407_21450).trans <| (segR (by decide) r_21450_21484).trans <| (segR (by decide) r_21484_21515).trans <| (segR (by decide) r_21515_21545).trans <| (segR (by decide) r_21545_21582).trans <| (segR (by decide) r_21582_21618).trans <| (segR (by decide) r_21618_21647).trans <| (segR (by decide) r_21647_21677).trans <| (segR (by decide) r_21677_21705).trans <| (segR (by decide) r_21705_21736).trans <| (segR (by decide) r_21736_21764).trans <| (segR (by decide) r_21764_21793).trans <| (segR (by decide) r_21793_21832).trans <| (segR (by decide) r_21832_21861).trans <| (segR (by decide) r_21861_21891).trans <| (segR (by decide) r_21891_21922).trans <| (segR (by decide) r_21922_21950).trans <| (segR (by decide) r_21950_21978).trans <| (segR (by decide) r_21978_22016).trans <| (segR (by decide) r_22016_22047).trans <| (segR (by decide) r_22047_22075).trans <| (segR (by decide) r_22075_22104).trans <| (segR (by decide) r_22104_22135).trans <| segR (by decide) r_22135_22164

end PackLean.D44.Octinoct.KC
