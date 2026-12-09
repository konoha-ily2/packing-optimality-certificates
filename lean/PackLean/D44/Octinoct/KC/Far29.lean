-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f29 of the far segments 29 (v1.0.0 KR/Far29.lean), from the parts KR/Far29_q*.lean.
import PackLean.D44.Octinoct.KR.Far29_q0
import PackLean.D44.Octinoct.KR.Far29_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 26878 から歩 27779 まで（区間 30 本をつないだもの）。 -/
theorem f29 : (toks.drop 26878).foldl (wstepR P sbR) s_26878 = (toks.drop 27779).foldl (wstepR P sbR) s_27779 :=
  (segR (by decide) r_26878_26907).trans <| (segR (by decide) r_26907_26938).trans <| (segR (by decide) r_26938_26968).trans <| (segR (by decide) r_26968_26999).trans <| (segR (by decide) r_26999_27028).trans <| (segR (by decide) r_27028_27060).trans <| (segR (by decide) r_27060_27090).trans <| (segR (by decide) r_27090_27116).trans <| (segR (by decide) r_27116_27150).trans <| (segR (by decide) r_27150_27180).trans <| (segR (by decide) r_27180_27209).trans <| (segR (by decide) r_27209_27240).trans <| (segR (by decide) r_27240_27269).trans <| (segR (by decide) r_27269_27299).trans <| (segR (by decide) r_27299_27328).trans <| (segR (by decide) r_27328_27359).trans <| (segR (by decide) r_27359_27389).trans <| (segR (by decide) r_27389_27417).trans <| (segR (by decide) r_27417_27449).trans <| (segR (by decide) r_27449_27477).trans <| (segR (by decide) r_27477_27507).trans <| (segR (by decide) r_27507_27540).trans <| (segR (by decide) r_27540_27568).trans <| (segR (by decide) r_27568_27598).trans <| (segR (by decide) r_27598_27628).trans <| (segR (by decide) r_27628_27658).trans <| (segR (by decide) r_27658_27688).trans <| (segR (by decide) r_27688_27718).trans <| (segR (by decide) r_27718_27749).trans <| segR (by decide) r_27749_27779

end PackLean.D44.Octinoct.KC
