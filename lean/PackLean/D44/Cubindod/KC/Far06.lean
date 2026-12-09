-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f06 of the far segments 06 (v1.0.0 KR/Far06.lean), from the parts KR/Far06_q*.lean.
import PackLean.D44.Cubindod.KR.Far06_q0
import PackLean.D44.Cubindod.KR.Far06_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 5498 から歩 6397 まで（区間 30 本をつないだもの）。 -/
theorem f06 : (toks.drop 5498).foldl (wstepR P sbR) s_5498 = (toks.drop 6397).foldl (wstepR P sbR) s_6397 :=
  (segR (by decide) r_5498_5527).trans <| (segR (by decide) r_5527_5557).trans <| (segR (by decide) r_5557_5587).trans <| (segR (by decide) r_5587_5616).trans <| (segR (by decide) r_5616_5647).trans <| (segR (by decide) r_5647_5677).trans <| (segR (by decide) r_5677_5706).trans <| (segR (by decide) r_5706_5736).trans <| (segR (by decide) r_5736_5769).trans <| (segR (by decide) r_5769_5797).trans <| (segR (by decide) r_5797_5832).trans <| (segR (by decide) r_5832_5861).trans <| (segR (by decide) r_5861_5889).trans <| (segR (by decide) r_5889_5919).trans <| (segR (by decide) r_5919_5948).trans <| (segR (by decide) r_5948_5977).trans <| (segR (by decide) r_5977_6009).trans <| (segR (by decide) r_6009_6037).trans <| (segR (by decide) r_6037_6068).trans <| (segR (by decide) r_6068_6098).trans <| (segR (by decide) r_6098_6128).trans <| (segR (by decide) r_6128_6157).trans <| (segR (by decide) r_6157_6186).trans <| (segR (by decide) r_6186_6217).trans <| (segR (by decide) r_6217_6249).trans <| (segR (by decide) r_6249_6276).trans <| (segR (by decide) r_6276_6309).trans <| (segR (by decide) r_6309_6339).trans <| (segR (by decide) r_6339_6371).trans <| segR (by decide) r_6371_6397

end PackLean.D44.Cubindod.KC
