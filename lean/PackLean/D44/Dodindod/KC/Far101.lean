-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f101 of the far segments 101 (v1.0.0 KR/Far101.lean), from the parts KR/Far101_q*.lean.
import PackLean.D44.Dodindod.KR.Far101_q0
import PackLean.D44.Dodindod.KR.Far101_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 94630 から歩 95534 まで（区間 30 本をつないだもの）。 -/
theorem f101 : (toks.drop 94630).foldl (wstepR P sbR) s_94630 = (toks.drop 95534).foldl (wstepR P sbR) s_95534 :=
  (segR (by decide) r_94630_94657).trans <| (segR (by decide) r_94657_94692).trans <| (segR (by decide) r_94692_94722).trans <| (segR (by decide) r_94722_94752).trans <| (segR (by decide) r_94752_94781).trans <| (segR (by decide) r_94781_94810).trans <| (segR (by decide) r_94810_94840).trans <| (segR (by decide) r_94840_94870).trans <| (segR (by decide) r_94870_94901).trans <| (segR (by decide) r_94901_94933).trans <| (segR (by decide) r_94933_94962).trans <| (segR (by decide) r_94962_94992).trans <| (segR (by decide) r_94992_95021).trans <| (segR (by decide) r_95021_95051).trans <| (segR (by decide) r_95051_95080).trans <| (segR (by decide) r_95080_95113).trans <| (segR (by decide) r_95113_95141).trans <| (segR (by decide) r_95141_95173).trans <| (segR (by decide) r_95173_95203).trans <| (segR (by decide) r_95203_95232).trans <| (segR (by decide) r_95232_95262).trans <| (segR (by decide) r_95262_95292).trans <| (segR (by decide) r_95292_95324).trans <| (segR (by decide) r_95324_95352).trans <| (segR (by decide) r_95352_95384).trans <| (segR (by decide) r_95384_95413).trans <| (segR (by decide) r_95413_95443).trans <| (segR (by decide) r_95443_95473).trans <| (segR (by decide) r_95473_95504).trans <| segR (by decide) r_95504_95534

end PackLean.D44.Dodindod.KC
