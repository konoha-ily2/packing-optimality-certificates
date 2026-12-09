-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f21 of the far segments 21 (v1.0.0 KR/Far21.lean), from the parts KR/Far21_q*.lean.
import PackLean.D44.Octinoct.KR.Far21_q0
import PackLean.D44.Octinoct.KR.Far21_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 19348 から歩 20243 まで（区間 30 本をつないだもの）。 -/
theorem f21 : (toks.drop 19348).foldl (wstepR P sbR) s_19348 = (toks.drop 20243).foldl (wstepR P sbR) s_20243 :=
  (segR (by decide) r_19348_19379).trans <| (segR (by decide) r_19379_19410).trans <| (segR (by decide) r_19410_19437).trans <| (segR (by decide) r_19437_19470).trans <| (segR (by decide) r_19470_19499).trans <| (segR (by decide) r_19499_19525).trans <| (segR (by decide) r_19525_19557).trans <| (segR (by decide) r_19557_19586).trans <| (segR (by decide) r_19586_19616).trans <| (segR (by decide) r_19616_19646).trans <| (segR (by decide) r_19646_19673).trans <| (segR (by decide) r_19673_19708).trans <| (segR (by decide) r_19708_19738).trans <| (segR (by decide) r_19738_19764).trans <| (segR (by decide) r_19764_19797).trans <| (segR (by decide) r_19797_19823).trans <| (segR (by decide) r_19823_19855).trans <| (segR (by decide) r_19855_19890).trans <| (segR (by decide) r_19890_19917).trans <| (segR (by decide) r_19917_19946).trans <| (segR (by decide) r_19946_19976).trans <| (segR (by decide) r_19976_20003).trans <| (segR (by decide) r_20003_20036).trans <| (segR (by decide) r_20036_20064).trans <| (segR (by decide) r_20064_20097).trans <| (segR (by decide) r_20097_20123).trans <| (segR (by decide) r_20123_20154).trans <| (segR (by decide) r_20154_20182).trans <| (segR (by decide) r_20182_20213).trans <| segR (by decide) r_20213_20243

end PackLean.D44.Octinoct.KC
