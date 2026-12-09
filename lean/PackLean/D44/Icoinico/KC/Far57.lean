-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f57 of the far segments 57 (v1.0.0 KR/Far57.lean), from the parts KR/Far57_q*.lean.
import PackLean.D44.Icoinico.KR.Far57_q0
import PackLean.D44.Icoinico.KR.Far57_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 52095 から歩 52990 まで（区間 30 本をつないだもの）。 -/
theorem f57 : (toks.drop 52095).foldl (wstepR P sbR) s_52095 = (toks.drop 52990).foldl (wstepR P sbR) s_52990 :=
  (segR (by decide) r_52095_52123).trans <| (segR (by decide) r_52123_52151).trans <| (segR (by decide) r_52151_52183).trans <| (segR (by decide) r_52183_52212).trans <| (segR (by decide) r_52212_52241).trans <| (segR (by decide) r_52241_52275).trans <| (segR (by decide) r_52275_52300).trans <| (segR (by decide) r_52300_52332).trans <| (segR (by decide) r_52332_52360).trans <| (segR (by decide) r_52360_52389).trans <| (segR (by decide) r_52389_52422).trans <| (segR (by decide) r_52422_52450).trans <| (segR (by decide) r_52450_52484).trans <| (segR (by decide) r_52484_52510).trans <| (segR (by decide) r_52510_52541).trans <| (segR (by decide) r_52541_52569).trans <| (segR (by decide) r_52569_52599).trans <| (segR (by decide) r_52599_52627).trans <| (segR (by decide) r_52627_52658).trans <| (segR (by decide) r_52658_52692).trans <| (segR (by decide) r_52692_52721).trans <| (segR (by decide) r_52721_52750).trans <| (segR (by decide) r_52750_52776).trans <| (segR (by decide) r_52776_52806).trans <| (segR (by decide) r_52806_52835).trans <| (segR (by decide) r_52835_52869).trans <| (segR (by decide) r_52869_52898).trans <| (segR (by decide) r_52898_52929).trans <| (segR (by decide) r_52929_52959).trans <| segR (by decide) r_52959_52990

end PackLean.D44.Icoinico.KC
