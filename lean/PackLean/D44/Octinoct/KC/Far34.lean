-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f34 of the far segments 34 (v1.0.0 KR/Far34.lean), from the parts KR/Far34_q*.lean.
import PackLean.D44.Octinoct.KR.Far34_q0
import PackLean.D44.Octinoct.KR.Far34_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 31375 から歩 32327 まで（区間 30 本をつないだもの）。 -/
theorem f34 : (toks.drop 31375).foldl (wstepR P sbR) s_31375 = (toks.drop 32327).foldl (wstepR P sbR) s_32327 :=
  (segR (by decide) r_31375_31407).trans <| (segR (by decide) r_31407_31434).trans <| (segR (by decide) r_31434_31465).trans <| (segR (by decide) r_31465_31498).trans <| (segR (by decide) r_31498_31528).trans <| (segR (by decide) r_31528_31559).trans <| (segR (by decide) r_31559_31588).trans <| (segR (by decide) r_31588_31616).trans <| (segR (by decide) r_31616_31647).trans <| (segR (by decide) r_31647_31680).trans <| (segR (by decide) r_31680_31711).trans <| (segR (by decide) r_31711_31738).trans <| (segR (by decide) r_31738_31769).trans <| (segR (by decide) r_31769_31797).trans <| (segR (by decide) r_31797_31829).trans <| (segR (by decide) r_31829_31858).trans <| (segR (by decide) r_31858_31884).trans <| (segR (by decide) r_31884_31915).trans <| (segR (by decide) r_31915_31944).trans <| (segR (by decide) r_31944_31972).trans <| (segR (by decide) r_31972_32001).trans <| (segR (by decide) r_32001_32035).trans <| (segR (by decide) r_32035_32065).trans <| (segR (by decide) r_32065_32096).trans <| (segR (by decide) r_32096_32135).trans <| (segR (by decide) r_32135_32175).trans <| (segR (by decide) r_32175_32229).trans <| (segR (by decide) r_32229_32263).trans <| (segR (by decide) r_32263_32296).trans <| segR (by decide) r_32296_32327

end PackLean.D44.Octinoct.KC
