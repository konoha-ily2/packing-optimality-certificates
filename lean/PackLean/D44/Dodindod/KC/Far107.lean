-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f107 of the far segments 107 (v1.0.0 KR/Far107.lean), from the parts KR/Far107_q*.lean.
import PackLean.D44.Dodindod.KR.Far107_q0
import PackLean.D44.Dodindod.KR.Far107_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 100032 から歩 100934 まで（区間 30 本をつないだもの）。 -/
theorem f107 : (toks.drop 100032).foldl (wstepR P sbR) s_100032 = (toks.drop 100934).foldl (wstepR P sbR) s_100934 :=
  (segR (by decide) r_100032_100069).trans <| (segR (by decide) r_100069_100098).trans <| (segR (by decide) r_100098_100129).trans <| (segR (by decide) r_100129_100159).trans <| (segR (by decide) r_100159_100188).trans <| (segR (by decide) r_100188_100218).trans <| (segR (by decide) r_100218_100251).trans <| (segR (by decide) r_100251_100281).trans <| (segR (by decide) r_100281_100309).trans <| (segR (by decide) r_100309_100338).trans <| (segR (by decide) r_100338_100367).trans <| (segR (by decide) r_100367_100396).trans <| (segR (by decide) r_100396_100427).trans <| (segR (by decide) r_100427_100456).trans <| (segR (by decide) r_100456_100483).trans <| (segR (by decide) r_100483_100522).trans <| (segR (by decide) r_100522_100546).trans <| (segR (by decide) r_100546_100578).trans <| (segR (by decide) r_100578_100609).trans <| (segR (by decide) r_100609_100637).trans <| (segR (by decide) r_100637_100663).trans <| (segR (by decide) r_100663_100697).trans <| (segR (by decide) r_100697_100724).trans <| (segR (by decide) r_100724_100752).trans <| (segR (by decide) r_100752_100782).trans <| (segR (by decide) r_100782_100814).trans <| (segR (by decide) r_100814_100841).trans <| (segR (by decide) r_100841_100875).trans <| (segR (by decide) r_100875_100904).trans <| segR (by decide) r_100904_100934

end PackLean.D44.Dodindod.KC
