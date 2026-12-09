-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f34 of the far segments 34 (v1.0.0 KR/Far34.lean), from the parts KR/Far34_q*.lean.
import PackLean.D44.Cubindod.KR.Far34_q0
import PackLean.D44.Cubindod.KR.Far34_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 30876 から歩 31779 まで（区間 30 本をつないだもの）。 -/
theorem f34 : (toks.drop 30876).foldl (wstepR P sbR) s_30876 = (toks.drop 31779).foldl (wstepR P sbR) s_31779 :=
  (segR (by decide) r_30876_30905).trans <| (segR (by decide) r_30905_30935).trans <| (segR (by decide) r_30935_30965).trans <| (segR (by decide) r_30965_30995).trans <| (segR (by decide) r_30995_31024).trans <| (segR (by decide) r_31024_31057).trans <| (segR (by decide) r_31057_31087).trans <| (segR (by decide) r_31087_31119).trans <| (segR (by decide) r_31119_31147).trans <| (segR (by decide) r_31147_31177).trans <| (segR (by decide) r_31177_31207).trans <| (segR (by decide) r_31207_31233).trans <| (segR (by decide) r_31233_31270).trans <| (segR (by decide) r_31270_31297).trans <| (segR (by decide) r_31297_31327).trans <| (segR (by decide) r_31327_31357).trans <| (segR (by decide) r_31357_31386).trans <| (segR (by decide) r_31386_31415).trans <| (segR (by decide) r_31415_31447).trans <| (segR (by decide) r_31447_31476).trans <| (segR (by decide) r_31476_31509).trans <| (segR (by decide) r_31509_31537).trans <| (segR (by decide) r_31537_31571).trans <| (segR (by decide) r_31571_31599).trans <| (segR (by decide) r_31599_31628).trans <| (segR (by decide) r_31628_31655).trans <| (segR (by decide) r_31655_31685).trans <| (segR (by decide) r_31685_31722).trans <| (segR (by decide) r_31722_31748).trans <| segR (by decide) r_31748_31779

end PackLean.D44.Cubindod.KC
