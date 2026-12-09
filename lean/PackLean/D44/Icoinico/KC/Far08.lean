-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f08 of the far segments 08 (v1.0.0 KR/Far08.lean), from the parts KR/Far08_q*.lean.
import PackLean.D44.Icoinico.KR.Far08_q0
import PackLean.D44.Icoinico.KR.Far08_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 7407 から歩 8305 まで（区間 30 本をつないだもの）。 -/
theorem f08 : (toks.drop 7407).foldl (wstepR P sbR) s_7407 = (toks.drop 8305).foldl (wstepR P sbR) s_8305 :=
  (segR (by decide) r_7407_7435).trans <| (segR (by decide) r_7435_7465).trans <| (segR (by decide) r_7465_7495).trans <| (segR (by decide) r_7495_7524).trans <| (segR (by decide) r_7524_7555).trans <| (segR (by decide) r_7555_7586).trans <| (segR (by decide) r_7586_7616).trans <| (segR (by decide) r_7616_7646).trans <| (segR (by decide) r_7646_7678).trans <| (segR (by decide) r_7678_7706).trans <| (segR (by decide) r_7706_7736).trans <| (segR (by decide) r_7736_7763).trans <| (segR (by decide) r_7763_7797).trans <| (segR (by decide) r_7797_7829).trans <| (segR (by decide) r_7829_7858).trans <| (segR (by decide) r_7858_7888).trans <| (segR (by decide) r_7888_7917).trans <| (segR (by decide) r_7917_7949).trans <| (segR (by decide) r_7949_7976).trans <| (segR (by decide) r_7976_8004).trans <| (segR (by decide) r_8004_8035).trans <| (segR (by decide) r_8035_8067).trans <| (segR (by decide) r_8067_8099).trans <| (segR (by decide) r_8099_8126).trans <| (segR (by decide) r_8126_8157).trans <| (segR (by decide) r_8157_8188).trans <| (segR (by decide) r_8188_8217).trans <| (segR (by decide) r_8217_8247).trans <| (segR (by decide) r_8247_8279).trans <| segR (by decide) r_8279_8305

end PackLean.D44.Icoinico.KC
