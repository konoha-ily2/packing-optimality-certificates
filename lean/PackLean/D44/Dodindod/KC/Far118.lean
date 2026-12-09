-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f118 of the far segments 118 (v1.0.0 KR/Far118.lean), from the parts KR/Far118_q*.lean.
import PackLean.D44.Dodindod.KR.Far118_q0

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 110239 から歩 110666 まで（区間 11 本をつないだもの）。 -/
theorem f118 : (toks.drop 110239).foldl (wstepR P sbR) s_110239 = (toks.drop 110666).foldl (wstepR P sbR) s_110666 :=
  (segR (by decide) r_110239_110290).trans <| (segR (by decide) r_110290_110324).trans <| (segR (by decide) r_110324_110358).trans <| (segR (by decide) r_110358_110390).trans <| (segR (by decide) r_110390_110419).trans <| (segR (by decide) r_110419_110460).trans <| (segR (by decide) r_110460_110511).trans <| (segR (by decide) r_110511_110552).trans <| (segR (by decide) r_110552_110589).trans <| (segR (by decide) r_110589_110647).trans <| segR (by decide) r_110647_110666

end PackLean.D44.Dodindod.KC
