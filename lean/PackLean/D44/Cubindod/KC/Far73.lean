-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f73 of the far segments 73 (v1.0.0 KR/Far73.lean), from the parts KR/Far73_q*.lean.
import PackLean.D44.Cubindod.KR.Far73_q0
import PackLean.D44.Cubindod.KR.Far73_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 66264 から歩 67164 まで（区間 30 本をつないだもの）。 -/
theorem f73 : (toks.drop 66264).foldl (wstepR P sbR) s_66264 = (toks.drop 67164).foldl (wstepR P sbR) s_67164 :=
  (segR (by decide) r_66264_66291).trans <| (segR (by decide) r_66291_66321).trans <| (segR (by decide) r_66321_66349).trans <| (segR (by decide) r_66349_66386).trans <| (segR (by decide) r_66386_66416).trans <| (segR (by decide) r_66416_66445).trans <| (segR (by decide) r_66445_66477).trans <| (segR (by decide) r_66477_66503).trans <| (segR (by decide) r_66503_66533).trans <| (segR (by decide) r_66533_66562).trans <| (segR (by decide) r_66562_66594).trans <| (segR (by decide) r_66594_66627).trans <| (segR (by decide) r_66627_66652).trans <| (segR (by decide) r_66652_66684).trans <| (segR (by decide) r_66684_66710).trans <| (segR (by decide) r_66710_66742).trans <| (segR (by decide) r_66742_66771).trans <| (segR (by decide) r_66771_66802).trans <| (segR (by decide) r_66802_66833).trans <| (segR (by decide) r_66833_66861).trans <| (segR (by decide) r_66861_66897).trans <| (segR (by decide) r_66897_66923).trans <| (segR (by decide) r_66923_66954).trans <| (segR (by decide) r_66954_66984).trans <| (segR (by decide) r_66984_67012).trans <| (segR (by decide) r_67012_67046).trans <| (segR (by decide) r_67046_67074).trans <| (segR (by decide) r_67074_67104).trans <| (segR (by decide) r_67104_67134).trans <| segR (by decide) r_67134_67164

end PackLean.D44.Cubindod.KC
