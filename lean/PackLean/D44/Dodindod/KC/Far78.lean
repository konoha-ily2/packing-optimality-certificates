-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f78 of the far segments 78 (v1.0.0 KR/Far78.lean), from the parts KR/Far78_q*.lean.
import PackLean.D44.Dodindod.KR.Far78_q0
import PackLean.D44.Dodindod.KR.Far78_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 72933 から歩 73833 まで（区間 30 本をつないだもの）。 -/
theorem f78 : (toks.drop 72933).foldl (wstepR P sbR) s_72933 = (toks.drop 73833).foldl (wstepR P sbR) s_73833 :=
  (segR (by decide) r_72933_72965).trans <| (segR (by decide) r_72965_72992).trans <| (segR (by decide) r_72992_73023).trans <| (segR (by decide) r_73023_73050).trans <| (segR (by decide) r_73050_73079).trans <| (segR (by decide) r_73079_73114).trans <| (segR (by decide) r_73114_73143).trans <| (segR (by decide) r_73143_73171).trans <| (segR (by decide) r_73171_73203).trans <| (segR (by decide) r_73203_73231).trans <| (segR (by decide) r_73231_73259).trans <| (segR (by decide) r_73259_73296).trans <| (segR (by decide) r_73296_73325).trans <| (segR (by decide) r_73325_73356).trans <| (segR (by decide) r_73356_73383).trans <| (segR (by decide) r_73383_73416).trans <| (segR (by decide) r_73416_73445).trans <| (segR (by decide) r_73445_73475).trans <| (segR (by decide) r_73475_73503).trans <| (segR (by decide) r_73503_73535).trans <| (segR (by decide) r_73535_73566).trans <| (segR (by decide) r_73566_73593).trans <| (segR (by decide) r_73593_73623).trans <| (segR (by decide) r_73623_73654).trans <| (segR (by decide) r_73654_73684).trans <| (segR (by decide) r_73684_73713).trans <| (segR (by decide) r_73713_73741).trans <| (segR (by decide) r_73741_73776).trans <| (segR (by decide) r_73776_73806).trans <| segR (by decide) r_73806_73833

end PackLean.D44.Dodindod.KC
