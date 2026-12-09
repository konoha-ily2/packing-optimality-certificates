-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f104 of the far segments 104 (v1.0.0 KR/Far104.lean), from the parts KR/Far104_q*.lean.
import PackLean.D44.Cubindod.KR.Far104_q0

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 94310 から歩 94360 まで（区間 1 本をつないだもの）。 -/
theorem f104 : (toks.drop 94310).foldl (wstepR P sbR) s_94310 = (toks.drop 94360).foldl (wstepR P sbR) s_94360 :=
  segR (by decide) r_94310_94360

end PackLean.D44.Cubindod.KC
