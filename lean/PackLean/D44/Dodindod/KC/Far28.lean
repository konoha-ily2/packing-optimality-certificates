-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f28 of the far segments 28 (v1.0.0 KR/Far28.lean), from the parts KR/Far28_q*.lean.
import PackLean.D44.Dodindod.KR.Far28_q0
import PackLean.D44.Dodindod.KR.Far28_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 26256 から歩 27280 まで（区間 30 本をつないだもの）。 -/
theorem f28 : (toks.drop 26256).foldl (wstepR P sbR) s_26256 = (toks.drop 27280).foldl (wstepR P sbR) s_27280 :=
  (segR (by decide) r_26256_26285).trans <| (segR (by decide) r_26285_26323).trans <| (segR (by decide) r_26323_26351).trans <| (segR (by decide) r_26351_26379).trans <| (segR (by decide) r_26379_26409).trans <| (segR (by decide) r_26409_26438).trans <| (segR (by decide) r_26438_26467).trans <| (segR (by decide) r_26467_26498).trans <| (segR (by decide) r_26498_26527).trans <| (segR (by decide) r_26527_26556).trans <| (segR (by decide) r_26556_26586).trans <| (segR (by decide) r_26586_26613).trans <| (segR (by decide) r_26613_26647).trans <| (segR (by decide) r_26647_26674).trans <| (segR (by decide) r_26674_26705).trans <| (segR (by decide) r_26705_26736).trans <| (segR (by decide) r_26736_26777).trans <| (segR (by decide) r_26777_26826).trans <| (segR (by decide) r_26826_26853).trans <| (segR (by decide) r_26853_26885).trans <| (segR (by decide) r_26885_26916).trans <| (segR (by decide) r_26916_26956).trans <| (segR (by decide) r_26956_26999).trans <| (segR (by decide) r_26999_27025).trans <| (segR (by decide) r_27025_27053).trans <| (segR (by decide) r_27053_27084).trans <| (segR (by decide) r_27084_27122).trans <| (segR (by decide) r_27122_27153).trans <| (segR (by decide) r_27153_27198).trans <| segR (by decide) r_27198_27280

end PackLean.D44.Dodindod.KC
