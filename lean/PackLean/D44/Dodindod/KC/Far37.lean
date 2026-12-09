-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f37 of the far segments 37 (v1.0.0 KR/Far37.lean), from the parts KR/Far37_q*.lean.
import PackLean.D44.Dodindod.KR.Far37_q0
import PackLean.D44.Dodindod.KR.Far37_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 35100 から歩 36133 まで（区間 30 本をつないだもの）。 -/
theorem f37 : (toks.drop 35100).foldl (wstepR P sbR) s_35100 = (toks.drop 36133).foldl (wstepR P sbR) s_36133 :=
  (segR (by decide) r_35100_35129).trans <| (segR (by decide) r_35129_35173).trans <| (segR (by decide) r_35173_35213).trans <| (segR (by decide) r_35213_35254).trans <| (segR (by decide) r_35254_35299).trans <| (segR (by decide) r_35299_35343).trans <| (segR (by decide) r_35343_35409).trans <| (segR (by decide) r_35409_35441).trans <| (segR (by decide) r_35441_35478).trans <| (segR (by decide) r_35478_35509).trans <| (segR (by decide) r_35509_35557).trans <| (segR (by decide) r_35557_35591).trans <| (segR (by decide) r_35591_35624).trans <| (segR (by decide) r_35624_35652).trans <| (segR (by decide) r_35652_35684).trans <| (segR (by decide) r_35684_35713).trans <| (segR (by decide) r_35713_35745).trans <| (segR (by decide) r_35745_35776).trans <| (segR (by decide) r_35776_35805).trans <| (segR (by decide) r_35805_35834).trans <| (segR (by decide) r_35834_35865).trans <| (segR (by decide) r_35865_35894).trans <| (segR (by decide) r_35894_35924).trans <| (segR (by decide) r_35924_35953).trans <| (segR (by decide) r_35953_35984).trans <| (segR (by decide) r_35984_36014).trans <| (segR (by decide) r_36014_36042).trans <| (segR (by decide) r_36042_36072).trans <| (segR (by decide) r_36072_36104).trans <| segR (by decide) r_36104_36133

end PackLean.D44.Dodindod.KC
