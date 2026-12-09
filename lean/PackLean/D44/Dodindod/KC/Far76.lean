-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f76 of the far segments 76 (v1.0.0 KR/Far76.lean), from the parts KR/Far76_q*.lean.
import PackLean.D44.Dodindod.KR.Far76_q0
import PackLean.D44.Dodindod.KR.Far76_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 71131 から歩 72030 まで（区間 30 本をつないだもの）。 -/
theorem f76 : (toks.drop 71131).foldl (wstepR P sbR) s_71131 = (toks.drop 72030).foldl (wstepR P sbR) s_72030 :=
  (segR (by decide) r_71131_71162).trans <| (segR (by decide) r_71162_71190).trans <| (segR (by decide) r_71190_71221).trans <| (segR (by decide) r_71221_71249).trans <| (segR (by decide) r_71249_71281).trans <| (segR (by decide) r_71281_71310).trans <| (segR (by decide) r_71310_71339).trans <| (segR (by decide) r_71339_71369).trans <| (segR (by decide) r_71369_71403).trans <| (segR (by decide) r_71403_71432).trans <| (segR (by decide) r_71432_71463).trans <| (segR (by decide) r_71463_71494).trans <| (segR (by decide) r_71494_71523).trans <| (segR (by decide) r_71523_71550).trans <| (segR (by decide) r_71550_71584).trans <| (segR (by decide) r_71584_71610).trans <| (segR (by decide) r_71610_71639).trans <| (segR (by decide) r_71639_71671).trans <| (segR (by decide) r_71671_71706).trans <| (segR (by decide) r_71706_71735).trans <| (segR (by decide) r_71735_71764).trans <| (segR (by decide) r_71764_71795).trans <| (segR (by decide) r_71795_71825).trans <| (segR (by decide) r_71825_71852).trans <| (segR (by decide) r_71852_71880).trans <| (segR (by decide) r_71880_71911).trans <| (segR (by decide) r_71911_71943).trans <| (segR (by decide) r_71943_71968).trans <| (segR (by decide) r_71968_72001).trans <| segR (by decide) r_72001_72030

end PackLean.D44.Dodindod.KC
