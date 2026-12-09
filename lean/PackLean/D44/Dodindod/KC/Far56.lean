-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f56 of the far segments 56 (v1.0.0 KR/Far56.lean), from the parts KR/Far56_q*.lean.
import PackLean.D44.Dodindod.KR.Far56_q0
import PackLean.D44.Dodindod.KR.Far56_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 53005 から歩 53914 まで（区間 30 本をつないだもの）。 -/
theorem f56 : (toks.drop 53005).foldl (wstepR P sbR) s_53005 = (toks.drop 53914).foldl (wstepR P sbR) s_53914 :=
  (segR (by decide) r_53005_53037).trans <| (segR (by decide) r_53037_53066).trans <| (segR (by decide) r_53066_53097).trans <| (segR (by decide) r_53097_53127).trans <| (segR (by decide) r_53127_53158).trans <| (segR (by decide) r_53158_53188).trans <| (segR (by decide) r_53188_53218).trans <| (segR (by decide) r_53218_53246).trans <| (segR (by decide) r_53246_53278).trans <| (segR (by decide) r_53278_53307).trans <| (segR (by decide) r_53307_53337).trans <| (segR (by decide) r_53337_53367).trans <| (segR (by decide) r_53367_53398).trans <| (segR (by decide) r_53398_53426).trans <| (segR (by decide) r_53426_53458).trans <| (segR (by decide) r_53458_53484).trans <| (segR (by decide) r_53484_53517).trans <| (segR (by decide) r_53517_53547).trans <| (segR (by decide) r_53547_53580).trans <| (segR (by decide) r_53580_53611).trans <| (segR (by decide) r_53611_53641).trans <| (segR (by decide) r_53641_53671).trans <| (segR (by decide) r_53671_53701).trans <| (segR (by decide) r_53701_53734).trans <| (segR (by decide) r_53734_53764).trans <| (segR (by decide) r_53764_53795).trans <| (segR (by decide) r_53795_53827).trans <| (segR (by decide) r_53827_53856).trans <| (segR (by decide) r_53856_53886).trans <| segR (by decide) r_53886_53914

end PackLean.D44.Dodindod.KC
