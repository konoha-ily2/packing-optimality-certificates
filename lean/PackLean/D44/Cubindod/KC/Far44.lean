-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f44 of the far segments 44 (v1.0.0 KR/Far44.lean), from the parts KR/Far44_q*.lean.
import PackLean.D44.Cubindod.KR.Far44_q0
import PackLean.D44.Cubindod.KR.Far44_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 40016 から歩 40949 まで（区間 30 本をつないだもの）。 -/
theorem f44 : (toks.drop 40016).foldl (wstepR P sbR) s_40016 = (toks.drop 40949).foldl (wstepR P sbR) s_40949 :=
  (segR (by decide) r_40016_40053).trans <| (segR (by decide) r_40053_40088).trans <| (segR (by decide) r_40088_40116).trans <| (segR (by decide) r_40116_40152).trans <| (segR (by decide) r_40152_40188).trans <| (segR (by decide) r_40188_40216).trans <| (segR (by decide) r_40216_40252).trans <| (segR (by decide) r_40252_40288).trans <| (segR (by decide) r_40288_40316).trans <| (segR (by decide) r_40316_40352).trans <| (segR (by decide) r_40352_40388).trans <| (segR (by decide) r_40388_40416).trans <| (segR (by decide) r_40416_40452).trans <| (segR (by decide) r_40452_40488).trans <| (segR (by decide) r_40488_40516).trans <| (segR (by decide) r_40516_40550).trans <| (segR (by decide) r_40550_40586).trans <| (segR (by decide) r_40586_40613).trans <| (segR (by decide) r_40613_40641).trans <| (segR (by decide) r_40641_40669).trans <| (segR (by decide) r_40669_40698).trans <| (segR (by decide) r_40698_40725).trans <| (segR (by decide) r_40725_40752).trans <| (segR (by decide) r_40752_40779).trans <| (segR (by decide) r_40779_40810).trans <| (segR (by decide) r_40810_40838).trans <| (segR (by decide) r_40838_40868).trans <| (segR (by decide) r_40868_40895).trans <| (segR (by decide) r_40895_40922).trans <| segR (by decide) r_40922_40949

end PackLean.D44.Cubindod.KC
