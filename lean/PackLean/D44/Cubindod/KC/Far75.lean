-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f75 of the far segments 75 (v1.0.0 KR/Far75.lean), from the parts KR/Far75_q*.lean.
import PackLean.D44.Cubindod.KR.Far75_q0
import PackLean.D44.Cubindod.KR.Far75_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 68061 から歩 68960 まで（区間 30 本をつないだもの）。 -/
theorem f75 : (toks.drop 68061).foldl (wstepR P sbR) s_68061 = (toks.drop 68960).foldl (wstepR P sbR) s_68960 :=
  (segR (by decide) r_68061_68089).trans <| (segR (by decide) r_68089_68122).trans <| (segR (by decide) r_68122_68154).trans <| (segR (by decide) r_68154_68182).trans <| (segR (by decide) r_68182_68213).trans <| (segR (by decide) r_68213_68241).trans <| (segR (by decide) r_68241_68273).trans <| (segR (by decide) r_68273_68299).trans <| (segR (by decide) r_68299_68330).trans <| (segR (by decide) r_68330_68361).trans <| (segR (by decide) r_68361_68392).trans <| (segR (by decide) r_68392_68426).trans <| (segR (by decide) r_68426_68452).trans <| (segR (by decide) r_68452_68479).trans <| (segR (by decide) r_68479_68513).trans <| (segR (by decide) r_68513_68540).trans <| (segR (by decide) r_68540_68570).trans <| (segR (by decide) r_68570_68598).trans <| (segR (by decide) r_68598_68626).trans <| (segR (by decide) r_68626_68658).trans <| (segR (by decide) r_68658_68689).trans <| (segR (by decide) r_68689_68716).trans <| (segR (by decide) r_68716_68747).trans <| (segR (by decide) r_68747_68781).trans <| (segR (by decide) r_68781_68812).trans <| (segR (by decide) r_68812_68842).trans <| (segR (by decide) r_68842_68871).trans <| (segR (by decide) r_68871_68903).trans <| (segR (by decide) r_68903_68929).trans <| segR (by decide) r_68929_68960

end PackLean.D44.Cubindod.KC
