-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f93 of the far segments 93 (v1.0.0 KR/Far93.lean), from the parts KR/Far93_q*.lean.
import PackLean.D44.Dodindod.KR.Far93_q0
import PackLean.D44.Dodindod.KR.Far93_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 86902 から歩 87870 まで（区間 30 本をつないだもの）。 -/
theorem f93 : (toks.drop 86902).foldl (wstepR P sbR) s_86902 = (toks.drop 87870).foldl (wstepR P sbR) s_87870 :=
  (segR (by decide) r_86902_86929).trans <| (segR (by decide) r_86929_86967).trans <| (segR (by decide) r_86967_87008).trans <| (segR (by decide) r_87008_87037).trans <| (segR (by decide) r_87037_87068).trans <| (segR (by decide) r_87068_87097).trans <| (segR (by decide) r_87097_87129).trans <| (segR (by decide) r_87129_87154).trans <| (segR (by decide) r_87154_87186).trans <| (segR (by decide) r_87186_87218).trans <| (segR (by decide) r_87218_87246).trans <| (segR (by decide) r_87246_87277).trans <| (segR (by decide) r_87277_87305).trans <| (segR (by decide) r_87305_87334).trans <| (segR (by decide) r_87334_87366).trans <| (segR (by decide) r_87366_87395).trans <| (segR (by decide) r_87395_87437).trans <| (segR (by decide) r_87437_87474).trans <| (segR (by decide) r_87474_87503).trans <| (segR (by decide) r_87503_87532).trans <| (segR (by decide) r_87532_87565).trans <| (segR (by decide) r_87565_87599).trans <| (segR (by decide) r_87599_87635).trans <| (segR (by decide) r_87635_87666).trans <| (segR (by decide) r_87666_87699).trans <| (segR (by decide) r_87699_87738).trans <| (segR (by decide) r_87738_87767).trans <| (segR (by decide) r_87767_87797).trans <| (segR (by decide) r_87797_87826).trans <| segR (by decide) r_87826_87870

end PackLean.D44.Dodindod.KC
