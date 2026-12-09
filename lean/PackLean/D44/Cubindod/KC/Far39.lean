-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f39 of the far segments 39 (v1.0.0 KR/Far39.lean), from the parts KR/Far39_q*.lean.
import PackLean.D44.Cubindod.KR.Far39_q0
import PackLean.D44.Cubindod.KR.Far39_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 35387 から歩 36270 まで（区間 30 本をつないだもの）。 -/
theorem f39 : (toks.drop 35387).foldl (wstepR P sbR) s_35387 = (toks.drop 36270).foldl (wstepR P sbR) s_36270 :=
  (segR (by decide) r_35387_35418).trans <| (segR (by decide) r_35418_35447).trans <| (segR (by decide) r_35447_35476).trans <| (segR (by decide) r_35476_35508).trans <| (segR (by decide) r_35508_35536).trans <| (segR (by decide) r_35536_35567).trans <| (segR (by decide) r_35567_35596).trans <| (segR (by decide) r_35596_35624).trans <| (segR (by decide) r_35624_35653).trans <| (segR (by decide) r_35653_35683).trans <| (segR (by decide) r_35683_35712).trans <| (segR (by decide) r_35712_35742).trans <| (segR (by decide) r_35742_35773).trans <| (segR (by decide) r_35773_35802).trans <| (segR (by decide) r_35802_35829).trans <| (segR (by decide) r_35829_35859).trans <| (segR (by decide) r_35859_35890).trans <| (segR (by decide) r_35890_35919).trans <| (segR (by decide) r_35919_35946).trans <| (segR (by decide) r_35946_35976).trans <| (segR (by decide) r_35976_36007).trans <| (segR (by decide) r_36007_36036).trans <| (segR (by decide) r_36036_36063).trans <| (segR (by decide) r_36063_36093).trans <| (segR (by decide) r_36093_36124).trans <| (segR (by decide) r_36124_36153).trans <| (segR (by decide) r_36153_36180).trans <| (segR (by decide) r_36180_36210).trans <| (segR (by decide) r_36210_36241).trans <| segR (by decide) r_36241_36270

end PackLean.D44.Cubindod.KC
