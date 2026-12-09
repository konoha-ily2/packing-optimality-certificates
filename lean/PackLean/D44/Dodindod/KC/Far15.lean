-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f15 of the far segments 15 (v1.0.0 KR/Far15.lean), from the parts KR/Far15_q*.lean.
import PackLean.D44.Dodindod.KR.Far15_q0
import PackLean.D44.Dodindod.KR.Far15_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 14293 から歩 15202 まで（区間 30 本をつないだもの）。 -/
theorem f15 : (toks.drop 14293).foldl (wstepR P sbR) s_14293 = (toks.drop 15202).foldl (wstepR P sbR) s_15202 :=
  (segR (by decide) r_14293_14323).trans <| (segR (by decide) r_14323_14353).trans <| (segR (by decide) r_14353_14383).trans <| (segR (by decide) r_14383_14412).trans <| (segR (by decide) r_14412_14444).trans <| (segR (by decide) r_14444_14473).trans <| (segR (by decide) r_14473_14504).trans <| (segR (by decide) r_14504_14533).trans <| (segR (by decide) r_14533_14564).trans <| (segR (by decide) r_14564_14593).trans <| (segR (by decide) r_14593_14625).trans <| (segR (by decide) r_14625_14652).trans <| (segR (by decide) r_14652_14683).trans <| (segR (by decide) r_14683_14712).trans <| (segR (by decide) r_14712_14742).trans <| (segR (by decide) r_14742_14773).trans <| (segR (by decide) r_14773_14802).trans <| (segR (by decide) r_14802_14834).trans <| (segR (by decide) r_14834_14861).trans <| (segR (by decide) r_14861_14897).trans <| (segR (by decide) r_14897_14928).trans <| (segR (by decide) r_14928_14956).trans <| (segR (by decide) r_14956_14987).trans <| (segR (by decide) r_14987_15019).trans <| (segR (by decide) r_15019_15051).trans <| (segR (by decide) r_15051_15083).trans <| (segR (by decide) r_15083_15113).trans <| (segR (by decide) r_15113_15143).trans <| (segR (by decide) r_15143_15173).trans <| segR (by decide) r_15173_15202

end PackLean.D44.Dodindod.KC
