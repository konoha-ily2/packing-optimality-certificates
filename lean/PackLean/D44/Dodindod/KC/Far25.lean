-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f25 of the far segments 25 (v1.0.0 KR/Far25.lean), from the parts KR/Far25_q*.lean.
import PackLean.D44.Dodindod.KR.Far25_q0
import PackLean.D44.Dodindod.KR.Far25_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 23557 から歩 24463 まで（区間 30 本をつないだもの）。 -/
theorem f25 : (toks.drop 23557).foldl (wstepR P sbR) s_23557 = (toks.drop 24463).foldl (wstepR P sbR) s_24463 :=
  (segR (by decide) r_23557_23589).trans <| (segR (by decide) r_23589_23622).trans <| (segR (by decide) r_23622_23652).trans <| (segR (by decide) r_23652_23679).trans <| (segR (by decide) r_23679_23708).trans <| (segR (by decide) r_23708_23738).trans <| (segR (by decide) r_23738_23773).trans <| (segR (by decide) r_23773_23801).trans <| (segR (by decide) r_23801_23831).trans <| (segR (by decide) r_23831_23862).trans <| (segR (by decide) r_23862_23891).trans <| (segR (by decide) r_23891_23924).trans <| (segR (by decide) r_23924_23953).trans <| (segR (by decide) r_23953_23982).trans <| (segR (by decide) r_23982_24011).trans <| (segR (by decide) r_24011_24042).trans <| (segR (by decide) r_24042_24069).trans <| (segR (by decide) r_24069_24103).trans <| (segR (by decide) r_24103_24131).trans <| (segR (by decide) r_24131_24160).trans <| (segR (by decide) r_24160_24191).trans <| (segR (by decide) r_24191_24221).trans <| (segR (by decide) r_24221_24250).trans <| (segR (by decide) r_24250_24281).trans <| (segR (by decide) r_24281_24308).trans <| (segR (by decide) r_24308_24341).trans <| (segR (by decide) r_24341_24371).trans <| (segR (by decide) r_24371_24403).trans <| (segR (by decide) r_24403_24434).trans <| segR (by decide) r_24434_24463

end PackLean.D44.Dodindod.KC
