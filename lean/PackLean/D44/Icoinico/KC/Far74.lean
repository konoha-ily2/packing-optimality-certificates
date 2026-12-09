-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f74 of the far segments 74 (v1.0.0 KR/Far74.lean), from the parts KR/Far74_q*.lean.
import PackLean.D44.Icoinico.KR.Far74_q0

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 67597 から歩 67934 まで（区間 9 本をつないだもの）。 -/
theorem f74 : (toks.drop 67597).foldl (wstepR P sbR) s_67597 = (toks.drop 67934).foldl (wstepR P sbR) s_67934 :=
  (segR (by decide) r_67597_67627).trans <| (segR (by decide) r_67627_67660).trans <| (segR (by decide) r_67660_67694).trans <| (segR (by decide) r_67694_67743).trans <| (segR (by decide) r_67743_67787).trans <| (segR (by decide) r_67787_67827).trans <| (segR (by decide) r_67827_67863).trans <| (segR (by decide) r_67863_67916).trans <| segR (by decide) r_67916_67934

end PackLean.D44.Icoinico.KC
