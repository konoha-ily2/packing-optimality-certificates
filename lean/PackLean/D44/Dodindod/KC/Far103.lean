-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f103 of the far segments 103 (v1.0.0 KR/Far103.lean), from the parts KR/Far103_q*.lean.
import PackLean.D44.Dodindod.KR.Far103_q0
import PackLean.D44.Dodindod.KR.Far103_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 96433 から歩 97335 まで（区間 30 本をつないだもの）。 -/
theorem f103 : (toks.drop 96433).foldl (wstepR P sbR) s_96433 = (toks.drop 97335).foldl (wstepR P sbR) s_97335 :=
  (segR (by decide) r_96433_96462).trans <| (segR (by decide) r_96462_96492).trans <| (segR (by decide) r_96492_96519).trans <| (segR (by decide) r_96519_96549).trans <| (segR (by decide) r_96549_96582).trans <| (segR (by decide) r_96582_96613).trans <| (segR (by decide) r_96613_96643).trans <| (segR (by decide) r_96643_96673).trans <| (segR (by decide) r_96673_96701).trans <| (segR (by decide) r_96701_96733).trans <| (segR (by decide) r_96733_96760).trans <| (segR (by decide) r_96760_96793).trans <| (segR (by decide) r_96793_96823).trans <| (segR (by decide) r_96823_96853).trans <| (segR (by decide) r_96853_96882).trans <| (segR (by decide) r_96882_96910).trans <| (segR (by decide) r_96910_96942).trans <| (segR (by decide) r_96942_96968).trans <| (segR (by decide) r_96968_97006).trans <| (segR (by decide) r_97006_97033).trans <| (segR (by decide) r_97033_97064).trans <| (segR (by decide) r_97064_97091).trans <| (segR (by decide) r_97091_97122).trans <| (segR (by decide) r_97122_97150).trans <| (segR (by decide) r_97150_97181).trans <| (segR (by decide) r_97181_97214).trans <| (segR (by decide) r_97214_97240).trans <| (segR (by decide) r_97240_97270).trans <| (segR (by decide) r_97270_97304).trans <| segR (by decide) r_97304_97335

end PackLean.D44.Dodindod.KC
