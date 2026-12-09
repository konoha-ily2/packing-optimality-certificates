-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f102 of the far segments 102 (v1.0.0 KR/Far102.lean), from the parts KR/Far102_q*.lean.
import PackLean.D44.Cubindod.KR.Far102_q0
import PackLean.D44.Cubindod.KR.Far102_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 92481 から歩 93367 まで（区間 30 本をつないだもの）。 -/
theorem f102 : (toks.drop 92481).foldl (wstepR P sbR) s_92481 = (toks.drop 93367).foldl (wstepR P sbR) s_93367 :=
  (segR (by decide) r_92481_92509).trans <| (segR (by decide) r_92509_92537).trans <| (segR (by decide) r_92537_92564).trans <| (segR (by decide) r_92564_92601).trans <| (segR (by decide) r_92601_92629).trans <| (segR (by decide) r_92629_92657).trans <| (segR (by decide) r_92657_92686).trans <| (segR (by decide) r_92686_92714).trans <| (segR (by decide) r_92714_92746).trans <| (segR (by decide) r_92746_92773).trans <| (segR (by decide) r_92773_92802).trans <| (segR (by decide) r_92802_92836).trans <| (segR (by decide) r_92836_92866).trans <| (segR (by decide) r_92866_92893).trans <| (segR (by decide) r_92893_92923).trans <| (segR (by decide) r_92923_92956).trans <| (segR (by decide) r_92956_92981).trans <| (segR (by decide) r_92981_93007).trans <| (segR (by decide) r_93007_93042).trans <| (segR (by decide) r_93042_93070).trans <| (segR (by decide) r_93070_93103).trans <| (segR (by decide) r_93103_93128).trans <| (segR (by decide) r_93128_93163).trans <| (segR (by decide) r_93163_93189).trans <| (segR (by decide) r_93189_93218).trans <| (segR (by decide) r_93218_93245).trans <| (segR (by decide) r_93245_93281).trans <| (segR (by decide) r_93281_93311).trans <| (segR (by decide) r_93311_93338).trans <| segR (by decide) r_93338_93367

end PackLean.D44.Cubindod.KC
