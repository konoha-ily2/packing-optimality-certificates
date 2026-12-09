-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f62 of the far segments 62 (v1.0.0 KR/Far62.lean), from the parts KR/Far62_q*.lean.
import PackLean.D44.Icoinico.KR.Far62_q0
import PackLean.D44.Icoinico.KR.Far62_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 56722 から歩 57620 まで（区間 30 本をつないだもの）。 -/
theorem f62 : (toks.drop 56722).foldl (wstepR P sbR) s_56722 = (toks.drop 57620).foldl (wstepR P sbR) s_57620 :=
  (segR (by decide) r_56722_56750).trans <| (segR (by decide) r_56750_56779).trans <| (segR (by decide) r_56779_56808).trans <| (segR (by decide) r_56808_56842).trans <| (segR (by decide) r_56842_56871).trans <| (segR (by decide) r_56871_56900).trans <| (segR (by decide) r_56900_56928).trans <| (segR (by decide) r_56928_56959).trans <| (segR (by decide) r_56959_56992).trans <| (segR (by decide) r_56992_57021).trans <| (segR (by decide) r_57021_57052).trans <| (segR (by decide) r_57052_57079).trans <| (segR (by decide) r_57079_57109).trans <| (segR (by decide) r_57109_57139).trans <| (segR (by decide) r_57139_57167).trans <| (segR (by decide) r_57167_57197).trans <| (segR (by decide) r_57197_57225).trans <| (segR (by decide) r_57225_57255).trans <| (segR (by decide) r_57255_57288).trans <| (segR (by decide) r_57288_57317).trans <| (segR (by decide) r_57317_57348).trans <| (segR (by decide) r_57348_57375).trans <| (segR (by decide) r_57375_57411).trans <| (segR (by decide) r_57411_57443).trans <| (segR (by decide) r_57443_57471).trans <| (segR (by decide) r_57471_57504).trans <| (segR (by decide) r_57504_57533).trans <| (segR (by decide) r_57533_57562).trans <| (segR (by decide) r_57562_57590).trans <| segR (by decide) r_57590_57620

end PackLean.D44.Icoinico.KC
