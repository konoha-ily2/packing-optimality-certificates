-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f12 of the far segments 12 (v1.0.0 KR/Far12.lean), from the parts KR/Far12_q*.lean.
import PackLean.D44.Cubindod.KR.Far12_q0
import PackLean.D44.Cubindod.KR.Far12_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 10898 から歩 11826 まで（区間 30 本をつないだもの）。 -/
theorem f12 : (toks.drop 10898).foldl (wstepR P sbR) s_10898 = (toks.drop 11826).foldl (wstepR P sbR) s_11826 :=
  (segR (by decide) r_10898_10927).trans <| (segR (by decide) r_10927_10956).trans <| (segR (by decide) r_10956_10987).trans <| (segR (by decide) r_10987_11016).trans <| (segR (by decide) r_11016_11048).trans <| (segR (by decide) r_11048_11080).trans <| (segR (by decide) r_11080_11110).trans <| (segR (by decide) r_11110_11138).trans <| (segR (by decide) r_11138_11169).trans <| (segR (by decide) r_11169_11196).trans <| (segR (by decide) r_11196_11229).trans <| (segR (by decide) r_11229_11257).trans <| (segR (by decide) r_11257_11286).trans <| (segR (by decide) r_11286_11320).trans <| (segR (by decide) r_11320_11350).trans <| (segR (by decide) r_11350_11380).trans <| (segR (by decide) r_11380_11407).trans <| (segR (by decide) r_11407_11437).trans <| (segR (by decide) r_11437_11468).trans <| (segR (by decide) r_11468_11497).trans <| (segR (by decide) r_11497_11526).trans <| (segR (by decide) r_11526_11558).trans <| (segR (by decide) r_11558_11590).trans <| (segR (by decide) r_11590_11619).trans <| (segR (by decide) r_11619_11648).trans <| (segR (by decide) r_11648_11677).trans <| (segR (by decide) r_11677_11708).trans <| (segR (by decide) r_11708_11737).trans <| (segR (by decide) r_11737_11765).trans <| segR (by decide) r_11765_11826

end PackLean.D44.Cubindod.KC
