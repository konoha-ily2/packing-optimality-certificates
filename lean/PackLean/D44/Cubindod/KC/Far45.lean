-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f45 of the far segments 45 (v1.0.0 KR/Far45.lean), from the parts KR/Far45_q*.lean.
import PackLean.D44.Cubindod.KR.Far45_q0
import PackLean.D44.Cubindod.KR.Far45_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 40949 から歩 41933 まで（区間 30 本をつないだもの）。 -/
theorem f45 : (toks.drop 40949).foldl (wstepR P sbR) s_40949 = (toks.drop 41933).foldl (wstepR P sbR) s_41933 :=
  (segR (by decide) r_40949_40980).trans <| (segR (by decide) r_40980_41008).trans <| (segR (by decide) r_41008_41038).trans <| (segR (by decide) r_41038_41065).trans <| (segR (by decide) r_41065_41092).trans <| (segR (by decide) r_41092_41119).trans <| (segR (by decide) r_41119_41150).trans <| (segR (by decide) r_41150_41178).trans <| (segR (by decide) r_41178_41208).trans <| (segR (by decide) r_41208_41235).trans <| (segR (by decide) r_41235_41262).trans <| (segR (by decide) r_41262_41289).trans <| (segR (by decide) r_41289_41320).trans <| (segR (by decide) r_41320_41348).trans <| (segR (by decide) r_41348_41378).trans <| (segR (by decide) r_41378_41405).trans <| (segR (by decide) r_41405_41431).trans <| (segR (by decide) r_41431_41459).trans <| (segR (by decide) r_41459_41490).trans <| (segR (by decide) r_41490_41528).trans <| (segR (by decide) r_41528_41601).trans <| (segR (by decide) r_41601_41640).trans <| (segR (by decide) r_41640_41671).trans <| (segR (by decide) r_41671_41699).trans <| (segR (by decide) r_41699_41731).trans <| (segR (by decide) r_41731_41769).trans <| (segR (by decide) r_41769_41808).trans <| (segR (by decide) r_41808_41850).trans <| (segR (by decide) r_41850_41895).trans <| segR (by decide) r_41895_41933

end PackLean.D44.Cubindod.KC
