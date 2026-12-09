-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f10 of the far segments 10 (v1.0.0 KR/Far10.lean), from the parts KR/Far10_q*.lean.
import PackLean.D44.Dodindod.KR.Far10_q0
import PackLean.D44.Dodindod.KR.Far10_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 9507 から歩 10406 まで（区間 30 本をつないだもの）。 -/
theorem f10 : (toks.drop 9507).foldl (wstepR P sbR) s_9507 = (toks.drop 10406).foldl (wstepR P sbR) s_10406 :=
  (segR (by decide) r_9507_9535).trans <| (segR (by decide) r_9535_9564).trans <| (segR (by decide) r_9564_9594).trans <| (segR (by decide) r_9594_9627).trans <| (segR (by decide) r_9627_9655).trans <| (segR (by decide) r_9655_9683).trans <| (segR (by decide) r_9683_9710).trans <| (segR (by decide) r_9710_9746).trans <| (segR (by decide) r_9746_9775).trans <| (segR (by decide) r_9775_9806).trans <| (segR (by decide) r_9806_9834).trans <| (segR (by decide) r_9834_9865).trans <| (segR (by decide) r_9865_9894).trans <| (segR (by decide) r_9894_9925).trans <| (segR (by decide) r_9925_9956).trans <| (segR (by decide) r_9956_9985).trans <| (segR (by decide) r_9985_10015).trans <| (segR (by decide) r_10015_10044).trans <| (segR (by decide) r_10044_10077).trans <| (segR (by decide) r_10077_10104).trans <| (segR (by decide) r_10104_10135).trans <| (segR (by decide) r_10135_10166).trans <| (segR (by decide) r_10166_10194).trans <| (segR (by decide) r_10194_10224).trans <| (segR (by decide) r_10224_10254).trans <| (segR (by decide) r_10254_10284).trans <| (segR (by decide) r_10284_10316).trans <| (segR (by decide) r_10316_10345).trans <| (segR (by decide) r_10345_10375).trans <| segR (by decide) r_10375_10406

end PackLean.D44.Dodindod.KC
