-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f94 of the far segments 94 (v1.0.0 KR/Far94.lean), from the parts KR/Far94_q*.lean.
import PackLean.D44.Cubindod.KR.Far94_q0
import PackLean.D44.Cubindod.KR.Far94_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 85136 から歩 86036 まで（区間 30 本をつないだもの）。 -/
theorem f94 : (toks.drop 85136).foldl (wstepR P sbR) s_85136 = (toks.drop 86036).foldl (wstepR P sbR) s_86036 :=
  (segR (by decide) r_85136_85163).trans <| (segR (by decide) r_85163_85194).trans <| (segR (by decide) r_85194_85220).trans <| (segR (by decide) r_85220_85252).trans <| (segR (by decide) r_85252_85284).trans <| (segR (by decide) r_85284_85311).trans <| (segR (by decide) r_85311_85343).trans <| (segR (by decide) r_85343_85372).trans <| (segR (by decide) r_85372_85409).trans <| (segR (by decide) r_85409_85435).trans <| (segR (by decide) r_85435_85465).trans <| (segR (by decide) r_85465_85494).trans <| (segR (by decide) r_85494_85526).trans <| (segR (by decide) r_85526_85553).trans <| (segR (by decide) r_85553_85587).trans <| (segR (by decide) r_85587_85613).trans <| (segR (by decide) r_85613_85646).trans <| (segR (by decide) r_85646_85674).trans <| (segR (by decide) r_85674_85704).trans <| (segR (by decide) r_85704_85731).trans <| (segR (by decide) r_85731_85764).trans <| (segR (by decide) r_85764_85793).trans <| (segR (by decide) r_85793_85827).trans <| (segR (by decide) r_85827_85854).trans <| (segR (by decide) r_85854_85882).trans <| (segR (by decide) r_85882_85913).trans <| (segR (by decide) r_85913_85941).trans <| (segR (by decide) r_85941_85969).trans <| (segR (by decide) r_85969_86000).trans <| segR (by decide) r_86000_86036

end PackLean.D44.Cubindod.KC
