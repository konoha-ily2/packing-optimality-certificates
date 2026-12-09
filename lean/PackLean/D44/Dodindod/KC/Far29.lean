-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f29 of the far segments 29 (v1.0.0 KR/Far29.lean), from the parts KR/Far29_q*.lean.
import PackLean.D44.Dodindod.KR.Far29_q0
import PackLean.D44.Dodindod.KR.Far29_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 27280 から歩 28263 まで（区間 30 本をつないだもの）。 -/
theorem f29 : (toks.drop 27280).foldl (wstepR P sbR) s_27280 = (toks.drop 28263).foldl (wstepR P sbR) s_28263 :=
  (segR (by decide) r_27280_27319).trans <| (segR (by decide) r_27319_27365).trans <| (segR (by decide) r_27365_27406).trans <| (segR (by decide) r_27406_27445).trans <| (segR (by decide) r_27445_27490).trans <| (segR (by decide) r_27490_27529).trans <| (segR (by decide) r_27529_27571).trans <| (segR (by decide) r_27571_27603).trans <| (segR (by decide) r_27603_27634).trans <| (segR (by decide) r_27634_27664).trans <| (segR (by decide) r_27664_27693).trans <| (segR (by decide) r_27693_27722).trans <| (segR (by decide) r_27722_27752).trans <| (segR (by decide) r_27752_27783).trans <| (segR (by decide) r_27783_27811).trans <| (segR (by decide) r_27811_27842).trans <| (segR (by decide) r_27842_27874).trans <| (segR (by decide) r_27874_27902).trans <| (segR (by decide) r_27902_27935).trans <| (segR (by decide) r_27935_27964).trans <| (segR (by decide) r_27964_27995).trans <| (segR (by decide) r_27995_28023).trans <| (segR (by decide) r_28023_28054).trans <| (segR (by decide) r_28054_28086).trans <| (segR (by decide) r_28086_28114).trans <| (segR (by decide) r_28114_28146).trans <| (segR (by decide) r_28146_28176).trans <| (segR (by decide) r_28176_28206).trans <| (segR (by decide) r_28206_28237).trans <| segR (by decide) r_28237_28263

end PackLean.D44.Dodindod.KC
