-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f90 of the far segments 90 (v1.0.0 KR/Far90.lean), from the parts KR/Far90_q*.lean.
import PackLean.D44.Cubindod.KR.Far90_q0
import PackLean.D44.Cubindod.KR.Far90_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 81540 から歩 82440 まで（区間 30 本をつないだもの）。 -/
theorem f90 : (toks.drop 81540).foldl (wstepR P sbR) s_81540 = (toks.drop 82440).foldl (wstepR P sbR) s_82440 :=
  (segR (by decide) r_81540_81566).trans <| (segR (by decide) r_81566_81600).trans <| (segR (by decide) r_81600_81631).trans <| (segR (by decide) r_81631_81658).trans <| (segR (by decide) r_81658_81687).trans <| (segR (by decide) r_81687_81720).trans <| (segR (by decide) r_81720_81751).trans <| (segR (by decide) r_81751_81781).trans <| (segR (by decide) r_81781_81809).trans <| (segR (by decide) r_81809_81839).trans <| (segR (by decide) r_81839_81873).trans <| (segR (by decide) r_81873_81901).trans <| (segR (by decide) r_81901_81932).trans <| (segR (by decide) r_81932_81963).trans <| (segR (by decide) r_81963_81990).trans <| (segR (by decide) r_81990_82020).trans <| (segR (by decide) r_82020_82051).trans <| (segR (by decide) r_82051_82082).trans <| (segR (by decide) r_82082_82110).trans <| (segR (by decide) r_82110_82140).trans <| (segR (by decide) r_82140_82173).trans <| (segR (by decide) r_82173_82200).trans <| (segR (by decide) r_82200_82229).trans <| (segR (by decide) r_82229_82257).trans <| (segR (by decide) r_82257_82287).trans <| (segR (by decide) r_82287_82318).trans <| (segR (by decide) r_82318_82346).trans <| (segR (by decide) r_82346_82378).trans <| (segR (by decide) r_82378_82406).trans <| segR (by decide) r_82406_82440

end PackLean.D44.Cubindod.KC
