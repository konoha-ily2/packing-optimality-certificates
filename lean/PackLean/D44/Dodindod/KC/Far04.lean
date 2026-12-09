-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f04 of the far segments 04 (v1.0.0 KR/Far04.lean), from the parts KR/Far04_q*.lean.
import PackLean.D44.Dodindod.KR.Far04_q0
import PackLean.D44.Dodindod.KR.Far04_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 3991 から歩 4995 まで（区間 30 本をつないだもの）。 -/
theorem f04 : (toks.drop 3991).foldl (wstepR P sbR) s_3991 = (toks.drop 4995).foldl (wstepR P sbR) s_4995 :=
  (segR (by decide) r_3991_4037).trans <| (segR (by decide) r_4037_4080).trans <| (segR (by decide) r_4080_4110).trans <| (segR (by decide) r_4110_4140).trans <| (segR (by decide) r_4140_4174).trans <| (segR (by decide) r_4174_4208).trans <| (segR (by decide) r_4208_4238).trans <| (segR (by decide) r_4238_4267).trans <| (segR (by decide) r_4267_4298).trans <| (segR (by decide) r_4298_4328).trans <| (segR (by decide) r_4328_4357).trans <| (segR (by decide) r_4357_4392).trans <| (segR (by decide) r_4392_4424).trans <| (segR (by decide) r_4424_4457).trans <| (segR (by decide) r_4457_4489).trans <| (segR (by decide) r_4489_4517).trans <| (segR (by decide) r_4517_4557).trans <| (segR (by decide) r_4557_4596).trans <| (segR (by decide) r_4596_4637).trans <| (segR (by decide) r_4637_4676).trans <| (segR (by decide) r_4676_4708).trans <| (segR (by decide) r_4708_4738).trans <| (segR (by decide) r_4738_4769).trans <| (segR (by decide) r_4769_4799).trans <| (segR (by decide) r_4799_4830).trans <| (segR (by decide) r_4830_4864).trans <| (segR (by decide) r_4864_4898).trans <| (segR (by decide) r_4898_4932).trans <| (segR (by decide) r_4932_4965).trans <| segR (by decide) r_4965_4995

end PackLean.D44.Dodindod.KC
