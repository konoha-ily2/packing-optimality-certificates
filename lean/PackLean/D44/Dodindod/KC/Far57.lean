-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f57 of the far segments 57 (v1.0.0 KR/Far57.lean), from the parts KR/Far57_q*.lean.
import PackLean.D44.Dodindod.KR.Far57_q0
import PackLean.D44.Dodindod.KR.Far57_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 53914 から歩 54814 まで（区間 30 本をつないだもの）。 -/
theorem f57 : (toks.drop 53914).foldl (wstepR P sbR) s_53914 = (toks.drop 54814).foldl (wstepR P sbR) s_54814 :=
  (segR (by decide) r_53914_53945).trans <| (segR (by decide) r_53945_53975).trans <| (segR (by decide) r_53975_54007).trans <| (segR (by decide) r_54007_54035).trans <| (segR (by decide) r_54035_54064).trans <| (segR (by decide) r_54064_54094).trans <| (segR (by decide) r_54094_54125).trans <| (segR (by decide) r_54125_54154).trans <| (segR (by decide) r_54154_54187).trans <| (segR (by decide) r_54187_54218).trans <| (segR (by decide) r_54218_54247).trans <| (segR (by decide) r_54247_54274).trans <| (segR (by decide) r_54274_54305).trans <| (segR (by decide) r_54305_54335).trans <| (segR (by decide) r_54335_54366).trans <| (segR (by decide) r_54366_54397).trans <| (segR (by decide) r_54397_54426).trans <| (segR (by decide) r_54426_54453).trans <| (segR (by decide) r_54453_54486).trans <| (segR (by decide) r_54486_54514).trans <| (segR (by decide) r_54514_54544).trans <| (segR (by decide) r_54544_54576).trans <| (segR (by decide) r_54576_54605).trans <| (segR (by decide) r_54605_54635).trans <| (segR (by decide) r_54635_54665).trans <| (segR (by decide) r_54665_54697).trans <| (segR (by decide) r_54697_54724).trans <| (segR (by decide) r_54724_54756).trans <| (segR (by decide) r_54756_54784).trans <| segR (by decide) r_54784_54814

end PackLean.D44.Dodindod.KC
