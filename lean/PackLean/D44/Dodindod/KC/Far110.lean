-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f110 of the far segments 110 (v1.0.0 KR/Far110.lean), from the parts KR/Far110_q*.lean.
import PackLean.D44.Dodindod.KR.Far110_q0
import PackLean.D44.Dodindod.KR.Far110_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 102733 から歩 103631 まで（区間 30 本をつないだもの）。 -/
theorem f110 : (toks.drop 102733).foldl (wstepR P sbR) s_102733 = (toks.drop 103631).foldl (wstepR P sbR) s_103631 :=
  (segR (by decide) r_102733_102762).trans <| (segR (by decide) r_102762_102791).trans <| (segR (by decide) r_102791_102824).trans <| (segR (by decide) r_102824_102852).trans <| (segR (by decide) r_102852_102885).trans <| (segR (by decide) r_102885_102910).trans <| (segR (by decide) r_102910_102939).trans <| (segR (by decide) r_102939_102974).trans <| (segR (by decide) r_102974_103000).trans <| (segR (by decide) r_103000_103030).trans <| (segR (by decide) r_103030_103061).trans <| (segR (by decide) r_103061_103090).trans <| (segR (by decide) r_103090_103121).trans <| (segR (by decide) r_103121_103149).trans <| (segR (by decide) r_103149_103182).trans <| (segR (by decide) r_103182_103209).trans <| (segR (by decide) r_103209_103241).trans <| (segR (by decide) r_103241_103270).trans <| (segR (by decide) r_103270_103301).trans <| (segR (by decide) r_103301_103332).trans <| (segR (by decide) r_103332_103360).trans <| (segR (by decide) r_103360_103392).trans <| (segR (by decide) r_103392_103419).trans <| (segR (by decide) r_103419_103450).trans <| (segR (by decide) r_103450_103477).trans <| (segR (by decide) r_103477_103514).trans <| (segR (by decide) r_103514_103542).trans <| (segR (by decide) r_103542_103571).trans <| (segR (by decide) r_103571_103600).trans <| segR (by decide) r_103600_103631

end PackLean.D44.Dodindod.KC
