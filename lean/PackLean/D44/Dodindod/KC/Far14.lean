-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f14 of the far segments 14 (v1.0.0 KR/Far14.lean), from the parts KR/Far14_q*.lean.
import PackLean.D44.Dodindod.KR.Far14_q0
import PackLean.D44.Dodindod.KR.Far14_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 13225 から歩 14293 まで（区間 30 本をつないだもの）。 -/
theorem f14 : (toks.drop 13225).foldl (wstepR P sbR) s_13225 = (toks.drop 14293).foldl (wstepR P sbR) s_14293 :=
  (segR (by decide) r_13225_13273).trans <| (segR (by decide) r_13273_13314).trans <| (segR (by decide) r_13314_13348).trans <| (segR (by decide) r_13348_13379).trans <| (segR (by decide) r_13379_13413).trans <| (segR (by decide) r_13413_13448).trans <| (segR (by decide) r_13448_13480).trans <| (segR (by decide) r_13480_13538).trans <| (segR (by decide) r_13538_13593).trans <| (segR (by decide) r_13593_13648).trans <| (segR (by decide) r_13648_13678).trans <| (segR (by decide) r_13678_13708).trans <| (segR (by decide) r_13708_13747).trans <| (segR (by decide) r_13747_13785).trans <| (segR (by decide) r_13785_13821).trans <| (segR (by decide) r_13821_13856).trans <| (segR (by decide) r_13856_13889).trans <| (segR (by decide) r_13889_13927).trans <| (segR (by decide) r_13927_13964).trans <| (segR (by decide) r_13964_13993).trans <| (segR (by decide) r_13993_14022).trans <| (segR (by decide) r_14022_14052).trans <| (segR (by decide) r_14052_14082).trans <| (segR (by decide) r_14082_14115).trans <| (segR (by decide) r_14115_14145).trans <| (segR (by decide) r_14145_14173).trans <| (segR (by decide) r_14173_14203).trans <| (segR (by decide) r_14203_14233).trans <| (segR (by decide) r_14233_14264).trans <| segR (by decide) r_14264_14293

end PackLean.D44.Dodindod.KC
