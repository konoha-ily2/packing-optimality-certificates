-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f64 of the far segments 64 (v1.0.0 KR/Far64.lean), from the parts KR/Far64_q*.lean.
import PackLean.D44.Cubindod.KR.Far64_q0
import PackLean.D44.Cubindod.KR.Far64_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 58171 から歩 59070 まで（区間 30 本をつないだもの）。 -/
theorem f64 : (toks.drop 58171).foldl (wstepR P sbR) s_58171 = (toks.drop 59070).foldl (wstepR P sbR) s_59070 :=
  (segR (by decide) r_58171_58200).trans <| (segR (by decide) r_58200_58229).trans <| (segR (by decide) r_58229_58258).trans <| (segR (by decide) r_58258_58289).trans <| (segR (by decide) r_58289_58318).trans <| (segR (by decide) r_58318_58349).trans <| (segR (by decide) r_58349_58379).trans <| (segR (by decide) r_58379_58407).trans <| (segR (by decide) r_58407_58441).trans <| (segR (by decide) r_58441_58466).trans <| (segR (by decide) r_58466_58498).trans <| (segR (by decide) r_58498_58529).trans <| (segR (by decide) r_58529_58561).trans <| (segR (by decide) r_58561_58590).trans <| (segR (by decide) r_58590_58617).trans <| (segR (by decide) r_58617_58651).trans <| (segR (by decide) r_58651_58678).trans <| (segR (by decide) r_58678_58708).trans <| (segR (by decide) r_58708_58737).trans <| (segR (by decide) r_58737_58770).trans <| (segR (by decide) r_58770_58801).trans <| (segR (by decide) r_58801_58830).trans <| (segR (by decide) r_58830_58862).trans <| (segR (by decide) r_58862_58891).trans <| (segR (by decide) r_58891_58922).trans <| (segR (by decide) r_58922_58953).trans <| (segR (by decide) r_58953_58980).trans <| (segR (by decide) r_58980_59015).trans <| (segR (by decide) r_59015_59042).trans <| segR (by decide) r_59042_59070

end PackLean.D44.Cubindod.KC
