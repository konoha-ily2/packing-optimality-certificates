-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f04 of the far segments 04 (v1.0.0 KR/Far04.lean), from the parts KR/Far04_q*.lean.
import PackLean.D44.Octinoct.KR.Far04_q0
import PackLean.D44.Octinoct.KR.Far04_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 3913 から歩 4815 まで（区間 30 本をつないだもの）。 -/
theorem f04 : (toks.drop 3913).foldl (wstepR P sbR) s_3913 = (toks.drop 4815).foldl (wstepR P sbR) s_4815 :=
  (segR (by decide) r_3913_3945).trans <| (segR (by decide) r_3945_3976).trans <| (segR (by decide) r_3976_4005).trans <| (segR (by decide) r_4005_4034).trans <| (segR (by decide) r_4034_4065).trans <| (segR (by decide) r_4065_4095).trans <| (segR (by decide) r_4095_4126).trans <| (segR (by decide) r_4126_4152).trans <| (segR (by decide) r_4152_4183).trans <| (segR (by decide) r_4183_4212).trans <| (segR (by decide) r_4212_4245).trans <| (segR (by decide) r_4245_4274).trans <| (segR (by decide) r_4274_4306).trans <| (segR (by decide) r_4306_4335).trans <| (segR (by decide) r_4335_4365).trans <| (segR (by decide) r_4365_4396).trans <| (segR (by decide) r_4396_4423).trans <| (segR (by decide) r_4423_4455).trans <| (segR (by decide) r_4455_4483).trans <| (segR (by decide) r_4483_4514).trans <| (segR (by decide) r_4514_4546).trans <| (segR (by decide) r_4546_4574).trans <| (segR (by decide) r_4574_4606).trans <| (segR (by decide) r_4606_4635).trans <| (segR (by decide) r_4635_4663).trans <| (segR (by decide) r_4663_4693).trans <| (segR (by decide) r_4693_4728).trans <| (segR (by decide) r_4728_4756).trans <| (segR (by decide) r_4756_4786).trans <| segR (by decide) r_4786_4815

end PackLean.D44.Octinoct.KC
