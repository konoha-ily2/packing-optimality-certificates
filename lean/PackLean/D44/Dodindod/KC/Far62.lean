-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f62 of the far segments 62 (v1.0.0 KR/Far62.lean), from the parts KR/Far62_q*.lean.
import PackLean.D44.Dodindod.KR.Far62_q0
import PackLean.D44.Dodindod.KR.Far62_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 58493 から歩 59431 まで（区間 30 本をつないだもの）。 -/
theorem f62 : (toks.drop 58493).foldl (wstepR P sbR) s_58493 = (toks.drop 59431).foldl (wstepR P sbR) s_59431 :=
  (segR (by decide) r_58493_58523).trans <| (segR (by decide) r_58523_58553).trans <| (segR (by decide) r_58553_58581).trans <| (segR (by decide) r_58581_58612).trans <| (segR (by decide) r_58612_58644).trans <| (segR (by decide) r_58644_58669).trans <| (segR (by decide) r_58669_58702).trans <| (segR (by decide) r_58702_58730).trans <| (segR (by decide) r_58730_58759).trans <| (segR (by decide) r_58759_58791).trans <| (segR (by decide) r_58791_58829).trans <| (segR (by decide) r_58829_58860).trans <| (segR (by decide) r_58860_58891).trans <| (segR (by decide) r_58891_58918).trans <| (segR (by decide) r_58918_58948).trans <| (segR (by decide) r_58948_58988).trans <| (segR (by decide) r_58988_59017).trans <| (segR (by decide) r_59017_59047).trans <| (segR (by decide) r_59047_59083).trans <| (segR (by decide) r_59083_59117).trans <| (segR (by decide) r_59117_59156).trans <| (segR (by decide) r_59156_59191).trans <| (segR (by decide) r_59191_59221).trans <| (segR (by decide) r_59221_59249).trans <| (segR (by decide) r_59249_59281).trans <| (segR (by decide) r_59281_59310).trans <| (segR (by decide) r_59310_59341).trans <| (segR (by decide) r_59341_59371).trans <| (segR (by decide) r_59371_59400).trans <| segR (by decide) r_59400_59431

end PackLean.D44.Dodindod.KC
