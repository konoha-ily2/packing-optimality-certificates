-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f34 of the far segments 34 (v1.0.0 KR/Far34.lean), from the parts KR/Far34_q*.lean.
import PackLean.D44.Icoinico.KR.Far34_q0
import PackLean.D44.Icoinico.KR.Far34_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 30806 から歩 31706 まで（区間 30 本をつないだもの）。 -/
theorem f34 : (toks.drop 30806).foldl (wstepR P sbR) s_30806 = (toks.drop 31706).foldl (wstepR P sbR) s_31706 :=
  (segR (by decide) r_30806_30833).trans <| (segR (by decide) r_30833_30862).trans <| (segR (by decide) r_30862_30897).trans <| (segR (by decide) r_30897_30926).trans <| (segR (by decide) r_30926_30958).trans <| (segR (by decide) r_30958_30985).trans <| (segR (by decide) r_30985_31015).trans <| (segR (by decide) r_31015_31045).trans <| (segR (by decide) r_31045_31076).trans <| (segR (by decide) r_31076_31104).trans <| (segR (by decide) r_31104_31137).trans <| (segR (by decide) r_31137_31164).trans <| (segR (by decide) r_31164_31192).trans <| (segR (by decide) r_31192_31221).trans <| (segR (by decide) r_31221_31255).trans <| (segR (by decide) r_31255_31284).trans <| (segR (by decide) r_31284_31315).trans <| (segR (by decide) r_31315_31345).trans <| (segR (by decide) r_31345_31374).trans <| (segR (by decide) r_31374_31406).trans <| (segR (by decide) r_31406_31436).trans <| (segR (by decide) r_31436_31465).trans <| (segR (by decide) r_31465_31496).trans <| (segR (by decide) r_31496_31524).trans <| (segR (by decide) r_31524_31553).trans <| (segR (by decide) r_31553_31584).trans <| (segR (by decide) r_31584_31615).trans <| (segR (by decide) r_31615_31646).trans <| (segR (by decide) r_31646_31676).trans <| segR (by decide) r_31676_31706

end PackLean.D44.Icoinico.KC
