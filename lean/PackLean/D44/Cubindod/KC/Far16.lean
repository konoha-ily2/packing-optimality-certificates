-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f16 of the far segments 16 (v1.0.0 KR/Far16.lean), from the parts KR/Far16_q*.lean.
import PackLean.D44.Cubindod.KR.Far16_q0
import PackLean.D44.Cubindod.KR.Far16_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 14566 から歩 15466 まで（区間 30 本をつないだもの）。 -/
theorem f16 : (toks.drop 14566).foldl (wstepR P sbR) s_14566 = (toks.drop 15466).foldl (wstepR P sbR) s_15466 :=
  (segR (by decide) r_14566_14593).trans <| (segR (by decide) r_14593_14621).trans <| (segR (by decide) r_14621_14655).trans <| (segR (by decide) r_14655_14685).trans <| (segR (by decide) r_14685_14716).trans <| (segR (by decide) r_14716_14746).trans <| (segR (by decide) r_14746_14772).trans <| (segR (by decide) r_14772_14803).trans <| (segR (by decide) r_14803_14830).trans <| (segR (by decide) r_14830_14863).trans <| (segR (by decide) r_14863_14897).trans <| (segR (by decide) r_14897_14927).trans <| (segR (by decide) r_14927_14957).trans <| (segR (by decide) r_14957_14988).trans <| (segR (by decide) r_14988_15016).trans <| (segR (by decide) r_15016_15048).trans <| (segR (by decide) r_15048_15077).trans <| (segR (by decide) r_15077_15106).trans <| (segR (by decide) r_15106_15134).trans <| (segR (by decide) r_15134_15166).trans <| (segR (by decide) r_15166_15196).trans <| (segR (by decide) r_15196_15226).trans <| (segR (by decide) r_15226_15255).trans <| (segR (by decide) r_15255_15284).trans <| (segR (by decide) r_15284_15316).trans <| (segR (by decide) r_15316_15341).trans <| (segR (by decide) r_15341_15375).trans <| (segR (by decide) r_15375_15401).trans <| (segR (by decide) r_15401_15436).trans <| segR (by decide) r_15436_15466

end PackLean.D44.Cubindod.KC
