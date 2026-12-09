-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f84 of the far segments 84 (v1.0.0 KR/Far84.lean), from the parts KR/Far84_q*.lean.
import PackLean.D44.Cubindod.KR.Far84_q0
import PackLean.D44.Cubindod.KR.Far84_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 76143 から歩 77049 まで（区間 30 本をつないだもの）。 -/
theorem f84 : (toks.drop 76143).foldl (wstepR P sbR) s_76143 = (toks.drop 77049).foldl (wstepR P sbR) s_77049 :=
  (segR (by decide) r_76143_76179).trans <| (segR (by decide) r_76179_76211).trans <| (segR (by decide) r_76211_76240).trans <| (segR (by decide) r_76240_76273).trans <| (segR (by decide) r_76273_76297).trans <| (segR (by decide) r_76297_76328).trans <| (segR (by decide) r_76328_76359).trans <| (segR (by decide) r_76359_76388).trans <| (segR (by decide) r_76388_76413).trans <| (segR (by decide) r_76413_76449).trans <| (segR (by decide) r_76449_76476).trans <| (segR (by decide) r_76476_76506).trans <| (segR (by decide) r_76506_76533).trans <| (segR (by decide) r_76533_76564).trans <| (segR (by decide) r_76564_76599).trans <| (segR (by decide) r_76599_76629).trans <| (segR (by decide) r_76629_76657).trans <| (segR (by decide) r_76657_76684).trans <| (segR (by decide) r_76684_76718).trans <| (segR (by decide) r_76718_76750).trans <| (segR (by decide) r_76750_76779).trans <| (segR (by decide) r_76779_76807).trans <| (segR (by decide) r_76807_76837).trans <| (segR (by decide) r_76837_76869).trans <| (segR (by decide) r_76869_76896).trans <| (segR (by decide) r_76896_76927).trans <| (segR (by decide) r_76927_76958).trans <| (segR (by decide) r_76958_76987).trans <| (segR (by decide) r_76987_77019).trans <| segR (by decide) r_77019_77049

end PackLean.D44.Cubindod.KC
