-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f113 of the far segments 113 (v1.0.0 KR/Far113.lean), from the parts KR/Far113_q*.lean.
import PackLean.D44.Dodindod.KR.Far113_q0
import PackLean.D44.Dodindod.KR.Far113_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 105437 から歩 106330 まで（区間 30 本をつないだもの）。 -/
theorem f113 : (toks.drop 105437).foldl (wstepR P sbR) s_105437 = (toks.drop 106330).foldl (wstepR P sbR) s_106330 :=
  (segR (by decide) r_105437_105465).trans <| (segR (by decide) r_105465_105494).trans <| (segR (by decide) r_105494_105525).trans <| (segR (by decide) r_105525_105556).trans <| (segR (by decide) r_105556_105582).trans <| (segR (by decide) r_105582_105613).trans <| (segR (by decide) r_105613_105641).trans <| (segR (by decide) r_105641_105673).trans <| (segR (by decide) r_105673_105700).trans <| (segR (by decide) r_105700_105730).trans <| (segR (by decide) r_105730_105763).trans <| (segR (by decide) r_105763_105791).trans <| (segR (by decide) r_105791_105820).trans <| (segR (by decide) r_105820_105851).trans <| (segR (by decide) r_105851_105880).trans <| (segR (by decide) r_105880_105910).trans <| (segR (by decide) r_105910_105945).trans <| (segR (by decide) r_105945_105976).trans <| (segR (by decide) r_105976_106006).trans <| (segR (by decide) r_106006_106036).trans <| (segR (by decide) r_106036_106066).trans <| (segR (by decide) r_106066_106094).trans <| (segR (by decide) r_106094_106122).trans <| (segR (by decide) r_106122_106152).trans <| (segR (by decide) r_106152_106184).trans <| (segR (by decide) r_106184_106215).trans <| (segR (by decide) r_106215_106245).trans <| (segR (by decide) r_106245_106271).trans <| (segR (by decide) r_106271_106302).trans <| segR (by decide) r_106302_106330

end PackLean.D44.Dodindod.KC
