-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f72 of the far segments 72 (v1.0.0 KR/Far72.lean), from the parts KR/Far72_q*.lean.
import PackLean.D44.Dodindod.KR.Far72_q0
import PackLean.D44.Dodindod.KR.Far72_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 67531 から歩 68429 まで（区間 30 本をつないだもの）。 -/
theorem f72 : (toks.drop 67531).foldl (wstepR P sbR) s_67531 = (toks.drop 68429).foldl (wstepR P sbR) s_68429 :=
  (segR (by decide) r_67531_67560).trans <| (segR (by decide) r_67560_67590).trans <| (segR (by decide) r_67590_67620).trans <| (segR (by decide) r_67620_67649).trans <| (segR (by decide) r_67649_67680).trans <| (segR (by decide) r_67680_67709).trans <| (segR (by decide) r_67709_67739).trans <| (segR (by decide) r_67739_67771).trans <| (segR (by decide) r_67771_67802).trans <| (segR (by decide) r_67802_67831).trans <| (segR (by decide) r_67831_67861).trans <| (segR (by decide) r_67861_67891).trans <| (segR (by decide) r_67891_67920).trans <| (segR (by decide) r_67920_67949).trans <| (segR (by decide) r_67949_67979).trans <| (segR (by decide) r_67979_68010).trans <| (segR (by decide) r_68010_68040).trans <| (segR (by decide) r_68040_68070).trans <| (segR (by decide) r_68070_68097).trans <| (segR (by decide) r_68097_68131).trans <| (segR (by decide) r_68131_68159).trans <| (segR (by decide) r_68159_68191).trans <| (segR (by decide) r_68191_68218).trans <| (segR (by decide) r_68218_68250).trans <| (segR (by decide) r_68250_68278).trans <| (segR (by decide) r_68278_68310).trans <| (segR (by decide) r_68310_68341).trans <| (segR (by decide) r_68341_68370).trans <| (segR (by decide) r_68370_68401).trans <| segR (by decide) r_68401_68429

end PackLean.D44.Dodindod.KC
