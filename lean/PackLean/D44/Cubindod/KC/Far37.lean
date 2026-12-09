-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f37 of the far segments 37 (v1.0.0 KR/Far37.lean), from the parts KR/Far37_q*.lean.
import PackLean.D44.Cubindod.KR.Far37_q0
import PackLean.D44.Cubindod.KR.Far37_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 33580 から歩 34482 まで（区間 30 本をつないだもの）。 -/
theorem f37 : (toks.drop 33580).foldl (wstepR P sbR) s_33580 = (toks.drop 34482).foldl (wstepR P sbR) s_34482 :=
  (segR (by decide) r_33580_33614).trans <| (segR (by decide) r_33614_33641).trans <| (segR (by decide) r_33641_33673).trans <| (segR (by decide) r_33673_33702).trans <| (segR (by decide) r_33702_33731).trans <| (segR (by decide) r_33731_33761).trans <| (segR (by decide) r_33761_33790).trans <| (segR (by decide) r_33790_33825).trans <| (segR (by decide) r_33825_33854).trans <| (segR (by decide) r_33854_33881).trans <| (segR (by decide) r_33881_33910).trans <| (segR (by decide) r_33910_33946).trans <| (segR (by decide) r_33946_33973).trans <| (segR (by decide) r_33973_34003).trans <| (segR (by decide) r_34003_34033).trans <| (segR (by decide) r_34033_34062).trans <| (segR (by decide) r_34062_34090).trans <| (segR (by decide) r_34090_34121).trans <| (segR (by decide) r_34121_34154).trans <| (segR (by decide) r_34154_34182).trans <| (segR (by decide) r_34182_34211).trans <| (segR (by decide) r_34211_34247).trans <| (segR (by decide) r_34247_34276).trans <| (segR (by decide) r_34276_34303).trans <| (segR (by decide) r_34303_34332).trans <| (segR (by decide) r_34332_34365).trans <| (segR (by decide) r_34365_34394).trans <| (segR (by decide) r_34394_34425).trans <| (segR (by decide) r_34425_34452).trans <| segR (by decide) r_34452_34482

end PackLean.D44.Cubindod.KC
