-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f15 of the far segments 15 (v1.0.0 KR/Far15.lean), from the parts KR/Far15_q*.lean.
import PackLean.D44.Cubindod.KR.Far15_q0
import PackLean.D44.Cubindod.KR.Far15_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 13660 から歩 14566 まで（区間 30 本をつないだもの）。 -/
theorem f15 : (toks.drop 13660).foldl (wstepR P sbR) s_13660 = (toks.drop 14566).foldl (wstepR P sbR) s_14566 :=
  (segR (by decide) r_13660_13693).trans <| (segR (by decide) r_13693_13722).trans <| (segR (by decide) r_13722_13756).trans <| (segR (by decide) r_13756_13783).trans <| (segR (by decide) r_13783_13817).trans <| (segR (by decide) r_13817_13844).trans <| (segR (by decide) r_13844_13876).trans <| (segR (by decide) r_13876_13903).trans <| (segR (by decide) r_13903_13936).trans <| (segR (by decide) r_13936_13968).trans <| (segR (by decide) r_13968_13994).trans <| (segR (by decide) r_13994_14023).trans <| (segR (by decide) r_14023_14056).trans <| (segR (by decide) r_14056_14085).trans <| (segR (by decide) r_14085_14115).trans <| (segR (by decide) r_14115_14144).trans <| (segR (by decide) r_14144_14175).trans <| (segR (by decide) r_14175_14205).trans <| (segR (by decide) r_14205_14231).trans <| (segR (by decide) r_14231_14262).trans <| (segR (by decide) r_14262_14290).trans <| (segR (by decide) r_14290_14323).trans <| (segR (by decide) r_14323_14349).trans <| (segR (by decide) r_14349_14385).trans <| (segR (by decide) r_14385_14417).trans <| (segR (by decide) r_14417_14443).trans <| (segR (by decide) r_14443_14477).trans <| (segR (by decide) r_14477_14505).trans <| (segR (by decide) r_14505_14537).trans <| segR (by decide) r_14537_14566

end PackLean.D44.Cubindod.KC
