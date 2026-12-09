-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f33 of the far segments 33 (v1.0.0 KR/Far33.lean), from the parts KR/Far33_q*.lean.
import PackLean.D44.Octinoct.KR.Far33_q0
import PackLean.D44.Octinoct.KR.Far33_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 30479 から歩 31375 まで（区間 30 本をつないだもの）。 -/
theorem f33 : (toks.drop 30479).foldl (wstepR P sbR) s_30479 = (toks.drop 31375).foldl (wstepR P sbR) s_31375 :=
  (segR (by decide) r_30479_30507).trans <| (segR (by decide) r_30507_30540).trans <| (segR (by decide) r_30540_30569).trans <| (segR (by decide) r_30569_30599).trans <| (segR (by decide) r_30599_30629).trans <| (segR (by decide) r_30629_30661).trans <| (segR (by decide) r_30661_30685).trans <| (segR (by decide) r_30685_30721).trans <| (segR (by decide) r_30721_30751).trans <| (segR (by decide) r_30751_30782).trans <| (segR (by decide) r_30782_30808).trans <| (segR (by decide) r_30808_30842).trans <| (segR (by decide) r_30842_30873).trans <| (segR (by decide) r_30873_30900).trans <| (segR (by decide) r_30900_30931).trans <| (segR (by decide) r_30931_30957).trans <| (segR (by decide) r_30957_30990).trans <| (segR (by decide) r_30990_31020).trans <| (segR (by decide) r_31020_31055).trans <| (segR (by decide) r_31055_31080).trans <| (segR (by decide) r_31080_31108).trans <| (segR (by decide) r_31108_31135).trans <| (segR (by decide) r_31135_31164).trans <| (segR (by decide) r_31164_31197).trans <| (segR (by decide) r_31197_31227).trans <| (segR (by decide) r_31227_31257).trans <| (segR (by decide) r_31257_31288).trans <| (segR (by decide) r_31288_31318).trans <| (segR (by decide) r_31318_31348).trans <| segR (by decide) r_31348_31375

end PackLean.D44.Octinoct.KC
