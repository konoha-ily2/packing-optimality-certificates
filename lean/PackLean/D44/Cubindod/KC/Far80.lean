-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f80 of the far segments 80 (v1.0.0 KR/Far80.lean), from the parts KR/Far80_q*.lean.
import PackLean.D44.Cubindod.KR.Far80_q0
import PackLean.D44.Cubindod.KR.Far80_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 72555 から歩 73452 まで（区間 30 本をつないだもの）。 -/
theorem f80 : (toks.drop 72555).foldl (wstepR P sbR) s_72555 = (toks.drop 73452).foldl (wstepR P sbR) s_73452 :=
  (segR (by decide) r_72555_72587).trans <| (segR (by decide) r_72587_72617).trans <| (segR (by decide) r_72617_72643).trans <| (segR (by decide) r_72643_72672).trans <| (segR (by decide) r_72672_72704).trans <| (segR (by decide) r_72704_72737).trans <| (segR (by decide) r_72737_72763).trans <| (segR (by decide) r_72763_72791).trans <| (segR (by decide) r_72791_72822).trans <| (segR (by decide) r_72822_72854).trans <| (segR (by decide) r_72854_72880).trans <| (segR (by decide) r_72880_72914).trans <| (segR (by decide) r_72914_72943).trans <| (segR (by decide) r_72943_72971).trans <| (segR (by decide) r_72971_73000).trans <| (segR (by decide) r_73000_73034).trans <| (segR (by decide) r_73034_73065).trans <| (segR (by decide) r_73065_73093).trans <| (segR (by decide) r_73093_73124).trans <| (segR (by decide) r_73124_73158).trans <| (segR (by decide) r_73158_73183).trans <| (segR (by decide) r_73183_73216).trans <| (segR (by decide) r_73216_73245).trans <| (segR (by decide) r_73245_73272).trans <| (segR (by decide) r_73272_73303).trans <| (segR (by decide) r_73303_73336).trans <| (segR (by decide) r_73336_73364).trans <| (segR (by decide) r_73364_73394).trans <| (segR (by decide) r_73394_73425).trans <| segR (by decide) r_73425_73452

end PackLean.D44.Cubindod.KC
