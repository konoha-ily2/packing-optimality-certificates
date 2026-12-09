-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f91 of the far segments 91 (v1.0.0 KR/Far91.lean), from the parts KR/Far91_q*.lean.
import PackLean.D44.Dodindod.KR.Far91_q0
import PackLean.D44.Dodindod.KR.Far91_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 85006 から歩 85958 まで（区間 30 本をつないだもの）。 -/
theorem f91 : (toks.drop 85006).foldl (wstepR P sbR) s_85006 = (toks.drop 85958).foldl (wstepR P sbR) s_85958 :=
  (segR (by decide) r_85006_85041).trans <| (segR (by decide) r_85041_85072).trans <| (segR (by decide) r_85072_85106).trans <| (segR (by decide) r_85106_85137).trans <| (segR (by decide) r_85137_85171).trans <| (segR (by decide) r_85171_85206).trans <| (segR (by decide) r_85206_85243).trans <| (segR (by decide) r_85243_85276).trans <| (segR (by decide) r_85276_85317).trans <| (segR (by decide) r_85317_85357).trans <| (segR (by decide) r_85357_85389).trans <| (segR (by decide) r_85389_85420).trans <| (segR (by decide) r_85420_85449).trans <| (segR (by decide) r_85449_85479).trans <| (segR (by decide) r_85479_85510).trans <| (segR (by decide) r_85510_85539).trans <| (segR (by decide) r_85539_85570).trans <| (segR (by decide) r_85570_85598).trans <| (segR (by decide) r_85598_85627).trans <| (segR (by decide) r_85627_85660).trans <| (segR (by decide) r_85660_85687).trans <| (segR (by decide) r_85687_85718).trans <| (segR (by decide) r_85718_85748).trans <| (segR (by decide) r_85748_85778).trans <| (segR (by decide) r_85778_85807).trans <| (segR (by decide) r_85807_85839).trans <| (segR (by decide) r_85839_85870).trans <| (segR (by decide) r_85870_85898).trans <| (segR (by decide) r_85898_85931).trans <| segR (by decide) r_85931_85958

end PackLean.D44.Dodindod.KC
