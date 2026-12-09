-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f25 of the far segments 25 (v1.0.0 KR/Far25.lean), from the parts KR/Far25_q*.lean.
import PackLean.D44.Cubindod.KR.Far25_q0
import PackLean.D44.Cubindod.KR.Far25_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 22684 から歩 23584 まで（区間 30 本をつないだもの）。 -/
theorem f25 : (toks.drop 22684).foldl (wstepR P sbR) s_22684 = (toks.drop 23584).foldl (wstepR P sbR) s_23584 :=
  (segR (by decide) r_22684_22715).trans <| (segR (by decide) r_22715_22741).trans <| (segR (by decide) r_22741_22773).trans <| (segR (by decide) r_22773_22797).trans <| (segR (by decide) r_22797_22834).trans <| (segR (by decide) r_22834_22862).trans <| (segR (by decide) r_22862_22893).trans <| (segR (by decide) r_22893_22923).trans <| (segR (by decide) r_22923_22953).trans <| (segR (by decide) r_22953_22982).trans <| (segR (by decide) r_22982_23010).trans <| (segR (by decide) r_23010_23040).trans <| (segR (by decide) r_23040_23067).trans <| (segR (by decide) r_23067_23100).trans <| (segR (by decide) r_23100_23136).trans <| (segR (by decide) r_23136_23163).trans <| (segR (by decide) r_23163_23193).trans <| (segR (by decide) r_23193_23224).trans <| (segR (by decide) r_23224_23248).trans <| (segR (by decide) r_23248_23284).trans <| (segR (by decide) r_23284_23311).trans <| (segR (by decide) r_23311_23342).trans <| (segR (by decide) r_23342_23373).trans <| (segR (by decide) r_23373_23404).trans <| (segR (by decide) r_23404_23432).trans <| (segR (by decide) r_23432_23464).trans <| (segR (by decide) r_23464_23489).trans <| (segR (by decide) r_23489_23522).trans <| (segR (by decide) r_23522_23547).trans <| segR (by decide) r_23547_23584

end PackLean.D44.Cubindod.KC
