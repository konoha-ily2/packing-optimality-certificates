-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f60 of the far segments 60 (v1.0.0 KR/Far60.lean), from the parts KR/Far60_q*.lean.
import PackLean.D44.Icoinico.KR.Far60_q0
import PackLean.D44.Icoinico.KR.Far60_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 54923 から歩 55820 まで（区間 30 本をつないだもの）。 -/
theorem f60 : (toks.drop 54923).foldl (wstepR P sbR) s_54923 = (toks.drop 55820).foldl (wstepR P sbR) s_55820 :=
  (segR (by decide) r_54923_54951).trans <| (segR (by decide) r_54951_54982).trans <| (segR (by decide) r_54982_55013).trans <| (segR (by decide) r_55013_55040).trans <| (segR (by decide) r_55040_55071).trans <| (segR (by decide) r_55071_55099).trans <| (segR (by decide) r_55099_55131).trans <| (segR (by decide) r_55131_55164).trans <| (segR (by decide) r_55164_55191).trans <| (segR (by decide) r_55191_55221).trans <| (segR (by decide) r_55221_55251).trans <| (segR (by decide) r_55251_55279).trans <| (segR (by decide) r_55279_55312).trans <| (segR (by decide) r_55312_55342).trans <| (segR (by decide) r_55342_55370).trans <| (segR (by decide) r_55370_55400).trans <| (segR (by decide) r_55400_55427).trans <| (segR (by decide) r_55427_55460).trans <| (segR (by decide) r_55460_55491).trans <| (segR (by decide) r_55491_55520).trans <| (segR (by decide) r_55520_55550).trans <| (segR (by decide) r_55550_55582).trans <| (segR (by decide) r_55582_55611).trans <| (segR (by decide) r_55611_55641).trans <| (segR (by decide) r_55641_55670).trans <| (segR (by decide) r_55670_55700).trans <| (segR (by decide) r_55700_55728).trans <| (segR (by decide) r_55728_55758).trans <| (segR (by decide) r_55758_55787).trans <| segR (by decide) r_55787_55820

end PackLean.D44.Icoinico.KC
