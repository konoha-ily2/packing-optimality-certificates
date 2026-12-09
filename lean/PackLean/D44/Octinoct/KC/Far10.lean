-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f10 of the far segments 10 (v1.0.0 KR/Far10.lean), from the parts KR/Far10_q*.lean.
import PackLean.D44.Octinoct.KR.Far10_q0
import PackLean.D44.Octinoct.KR.Far10_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 9314 から歩 10218 まで（区間 30 本をつないだもの）。 -/
theorem f10 : (toks.drop 9314).foldl (wstepR P sbR) s_9314 = (toks.drop 10218).foldl (wstepR P sbR) s_10218 :=
  (segR (by decide) r_9314_9349).trans <| (segR (by decide) r_9349_9378).trans <| (segR (by decide) r_9378_9407).trans <| (segR (by decide) r_9407_9434).trans <| (segR (by decide) r_9434_9468).trans <| (segR (by decide) r_9468_9498).trans <| (segR (by decide) r_9498_9526).trans <| (segR (by decide) r_9526_9557).trans <| (segR (by decide) r_9557_9585).trans <| (segR (by decide) r_9585_9616).trans <| (segR (by decide) r_9616_9646).trans <| (segR (by decide) r_9646_9676).trans <| (segR (by decide) r_9676_9707).trans <| (segR (by decide) r_9707_9736).trans <| (segR (by decide) r_9736_9765).trans <| (segR (by decide) r_9765_9796).trans <| (segR (by decide) r_9796_9823).trans <| (segR (by decide) r_9823_9851).trans <| (segR (by decide) r_9851_9885).trans <| (segR (by decide) r_9885_9917).trans <| (segR (by decide) r_9917_9948).trans <| (segR (by decide) r_9948_9977).trans <| (segR (by decide) r_9977_10004).trans <| (segR (by decide) r_10004_10036).trans <| (segR (by decide) r_10036_10065).trans <| (segR (by decide) r_10065_10096).trans <| (segR (by decide) r_10096_10123).trans <| (segR (by decide) r_10123_10156).trans <| (segR (by decide) r_10156_10187).trans <| segR (by decide) r_10187_10218

end PackLean.D44.Octinoct.KC
