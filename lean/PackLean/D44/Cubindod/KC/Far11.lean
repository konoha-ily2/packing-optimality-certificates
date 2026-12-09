-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f11 of the far segments 11 (v1.0.0 KR/Far11.lean), from the parts KR/Far11_q*.lean.
import PackLean.D44.Cubindod.KR.Far11_q0
import PackLean.D44.Cubindod.KR.Far11_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 9998 から歩 10898 まで（区間 30 本をつないだもの）。 -/
theorem f11 : (toks.drop 9998).foldl (wstepR P sbR) s_9998 = (toks.drop 10898).foldl (wstepR P sbR) s_10898 :=
  (segR (by decide) r_9998_10027).trans <| (segR (by decide) r_10027_10058).trans <| (segR (by decide) r_10058_10086).trans <| (segR (by decide) r_10086_10120).trans <| (segR (by decide) r_10120_10149).trans <| (segR (by decide) r_10149_10177).trans <| (segR (by decide) r_10177_10208).trans <| (segR (by decide) r_10208_10239).trans <| (segR (by decide) r_10239_10269).trans <| (segR (by decide) r_10269_10300).trans <| (segR (by decide) r_10300_10330).trans <| (segR (by decide) r_10330_10359).trans <| (segR (by decide) r_10359_10392).trans <| (segR (by decide) r_10392_10418).trans <| (segR (by decide) r_10418_10447).trans <| (segR (by decide) r_10447_10478).trans <| (segR (by decide) r_10478_10506).trans <| (segR (by decide) r_10506_10540).trans <| (segR (by decide) r_10540_10571).trans <| (segR (by decide) r_10571_10596).trans <| (segR (by decide) r_10596_10627).trans <| (segR (by decide) r_10627_10656).trans <| (segR (by decide) r_10656_10688).trans <| (segR (by decide) r_10688_10720).trans <| (segR (by decide) r_10720_10748).trans <| (segR (by decide) r_10748_10780).trans <| (segR (by decide) r_10780_10808).trans <| (segR (by decide) r_10808_10839).trans <| (segR (by decide) r_10839_10867).trans <| segR (by decide) r_10867_10898

end PackLean.D44.Cubindod.KC
