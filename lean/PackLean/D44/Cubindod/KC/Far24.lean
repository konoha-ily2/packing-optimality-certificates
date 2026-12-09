-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f24 of the far segments 24 (v1.0.0 KR/Far24.lean), from the parts KR/Far24_q*.lean.
import PackLean.D44.Cubindod.KR.Far24_q0
import PackLean.D44.Cubindod.KR.Far24_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 21780 から歩 22684 まで（区間 30 本をつないだもの）。 -/
theorem f24 : (toks.drop 21780).foldl (wstepR P sbR) s_21780 = (toks.drop 22684).foldl (wstepR P sbR) s_22684 :=
  (segR (by decide) r_21780_21812).trans <| (segR (by decide) r_21812_21838).trans <| (segR (by decide) r_21838_21874).trans <| (segR (by decide) r_21874_21901).trans <| (segR (by decide) r_21901_21929).trans <| (segR (by decide) r_21929_21961).trans <| (segR (by decide) r_21961_21990).trans <| (segR (by decide) r_21990_22020).trans <| (segR (by decide) r_22020_22049).trans <| (segR (by decide) r_22049_22078).trans <| (segR (by decide) r_22078_22110).trans <| (segR (by decide) r_22110_22135).trans <| (segR (by decide) r_22135_22169).trans <| (segR (by decide) r_22169_22195).trans <| (segR (by decide) r_22195_22229).trans <| (segR (by decide) r_22229_22260).trans <| (segR (by decide) r_22260_22292).trans <| (segR (by decide) r_22292_22321).trans <| (segR (by decide) r_22321_22354).trans <| (segR (by decide) r_22354_22381).trans <| (segR (by decide) r_22381_22408).trans <| (segR (by decide) r_22408_22444).trans <| (segR (by decide) r_22444_22471).trans <| (segR (by decide) r_22471_22502).trans <| (segR (by decide) r_22502_22531).trans <| (segR (by decide) r_22531_22561).trans <| (segR (by decide) r_22561_22589).trans <| (segR (by decide) r_22589_22621).trans <| (segR (by decide) r_22621_22647).trans <| segR (by decide) r_22647_22684

end PackLean.D44.Cubindod.KC
