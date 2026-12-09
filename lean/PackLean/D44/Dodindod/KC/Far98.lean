-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f98 of the far segments 98 (v1.0.0 KR/Far98.lean), from the parts KR/Far98_q*.lean.
import PackLean.D44.Dodindod.KR.Far98_q0
import PackLean.D44.Dodindod.KR.Far98_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 91770 から歩 92821 まで（区間 30 本をつないだもの）。 -/
theorem f98 : (toks.drop 91770).foldl (wstepR P sbR) s_91770 = (toks.drop 92821).foldl (wstepR P sbR) s_92821 :=
  (segR (by decide) r_91770_91803).trans <| (segR (by decide) r_91803_91835).trans <| (segR (by decide) r_91835_91870).trans <| (segR (by decide) r_91870_91917).trans <| (segR (by decide) r_91917_91944).trans <| (segR (by decide) r_91944_91973).trans <| (segR (by decide) r_91973_92003).trans <| (segR (by decide) r_92003_92032).trans <| (segR (by decide) r_92032_92064).trans <| (segR (by decide) r_92064_92116).trans <| (segR (by decide) r_92116_92146).trans <| (segR (by decide) r_92146_92185).trans <| (segR (by decide) r_92185_92227).trans <| (segR (by decide) r_92227_92266).trans <| (segR (by decide) r_92266_92317).trans <| (segR (by decide) r_92317_92381).trans <| (segR (by decide) r_92381_92411).trans <| (segR (by decide) r_92411_92440).trans <| (segR (by decide) r_92440_92469).trans <| (segR (by decide) r_92469_92515).trans <| (segR (by decide) r_92515_92543).trans <| (segR (by decide) r_92543_92573).trans <| (segR (by decide) r_92573_92603).trans <| (segR (by decide) r_92603_92640).trans <| (segR (by decide) r_92640_92668).trans <| (segR (by decide) r_92668_92702).trans <| (segR (by decide) r_92702_92731).trans <| (segR (by decide) r_92731_92763).trans <| (segR (by decide) r_92763_92791).trans <| segR (by decide) r_92791_92821

end PackLean.D44.Dodindod.KC
