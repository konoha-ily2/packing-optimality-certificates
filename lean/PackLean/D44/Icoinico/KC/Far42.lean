-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f42 of the far segments 42 (v1.0.0 KR/Far42.lean), from the parts KR/Far42_q*.lean.
import PackLean.D44.Icoinico.KR.Far42_q0
import PackLean.D44.Icoinico.KR.Far42_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 38078 から歩 39032 まで（区間 30 本をつないだもの）。 -/
theorem f42 : (toks.drop 38078).foldl (wstepR P sbR) s_38078 = (toks.drop 39032).foldl (wstepR P sbR) s_39032 :=
  (segR (by decide) r_38078_38116).trans <| (segR (by decide) r_38116_38148).trans <| (segR (by decide) r_38148_38177).trans <| (segR (by decide) r_38177_38209).trans <| (segR (by decide) r_38209_38251).trans <| (segR (by decide) r_38251_38285).trans <| (segR (by decide) r_38285_38312).trans <| (segR (by decide) r_38312_38343).trans <| (segR (by decide) r_38343_38376).trans <| (segR (by decide) r_38376_38406).trans <| (segR (by decide) r_38406_38435).trans <| (segR (by decide) r_38435_38464).trans <| (segR (by decide) r_38464_38491).trans <| (segR (by decide) r_38491_38526).trans <| (segR (by decide) r_38526_38553).trans <| (segR (by decide) r_38553_38587).trans <| (segR (by decide) r_38587_38618).trans <| (segR (by decide) r_38618_38643).trans <| (segR (by decide) r_38643_38670).trans <| (segR (by decide) r_38670_38707).trans <| (segR (by decide) r_38707_38739).trans <| (segR (by decide) r_38739_38769).trans <| (segR (by decide) r_38769_38805).trans <| (segR (by decide) r_38805_38833).trans <| (segR (by decide) r_38833_38871).trans <| (segR (by decide) r_38871_38906).trans <| (segR (by decide) r_38906_38934).trans <| (segR (by decide) r_38934_38969).trans <| (segR (by decide) r_38969_39002).trans <| segR (by decide) r_39002_39032

end PackLean.D44.Icoinico.KC
