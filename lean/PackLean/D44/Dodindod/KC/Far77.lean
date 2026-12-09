-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f77 of the far segments 77 (v1.0.0 KR/Far77.lean), from the parts KR/Far77_q*.lean.
import PackLean.D44.Dodindod.KR.Far77_q0
import PackLean.D44.Dodindod.KR.Far77_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 72030 から歩 72933 まで（区間 30 本をつないだもの）。 -/
theorem f77 : (toks.drop 72030).foldl (wstepR P sbR) s_72030 = (toks.drop 72933).foldl (wstepR P sbR) s_72933 :=
  (segR (by decide) r_72030_72058).trans <| (segR (by decide) r_72058_72091).trans <| (segR (by decide) r_72091_72118).trans <| (segR (by decide) r_72118_72147).trans <| (segR (by decide) r_72147_72183).trans <| (segR (by decide) r_72183_72213).trans <| (segR (by decide) r_72213_72245).trans <| (segR (by decide) r_72245_72275).trans <| (segR (by decide) r_72275_72304).trans <| (segR (by decide) r_72304_72334).trans <| (segR (by decide) r_72334_72364).trans <| (segR (by decide) r_72364_72392).trans <| (segR (by decide) r_72392_72423).trans <| (segR (by decide) r_72423_72454).trans <| (segR (by decide) r_72454_72483).trans <| (segR (by decide) r_72483_72514).trans <| (segR (by decide) r_72514_72542).trans <| (segR (by decide) r_72542_72573).trans <| (segR (by decide) r_72573_72603).trans <| (segR (by decide) r_72603_72635).trans <| (segR (by decide) r_72635_72663).trans <| (segR (by decide) r_72663_72694).trans <| (segR (by decide) r_72694_72723).trans <| (segR (by decide) r_72723_72752).trans <| (segR (by decide) r_72752_72781).trans <| (segR (by decide) r_72781_72813).trans <| (segR (by decide) r_72813_72843).trans <| (segR (by decide) r_72843_72872).trans <| (segR (by decide) r_72872_72901).trans <| segR (by decide) r_72901_72933

end PackLean.D44.Dodindod.KC
