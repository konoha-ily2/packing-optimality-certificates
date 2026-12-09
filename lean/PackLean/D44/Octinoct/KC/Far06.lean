-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f06 of the far segments 06 (v1.0.0 KR/Far06.lean), from the parts KR/Far06_q*.lean.
import PackLean.D44.Octinoct.KR.Far06_q0
import PackLean.D44.Octinoct.KR.Far06_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 5714 から歩 6613 まで（区間 30 本をつないだもの）。 -/
theorem f06 : (toks.drop 5714).foldl (wstepR P sbR) s_5714 = (toks.drop 6613).foldl (wstepR P sbR) s_6613 :=
  (segR (by decide) r_5714_5745).trans <| (segR (by decide) r_5745_5775).trans <| (segR (by decide) r_5775_5804).trans <| (segR (by decide) r_5804_5834).trans <| (segR (by decide) r_5834_5866).trans <| (segR (by decide) r_5866_5892).trans <| (segR (by decide) r_5892_5924).trans <| (segR (by decide) r_5924_5954).trans <| (segR (by decide) r_5954_5982).trans <| (segR (by decide) r_5982_6012).trans <| (segR (by decide) r_6012_6043).trans <| (segR (by decide) r_6043_6071).trans <| (segR (by decide) r_6071_6102).trans <| (segR (by decide) r_6102_6132).trans <| (segR (by decide) r_6132_6164).trans <| (segR (by decide) r_6164_6192).trans <| (segR (by decide) r_6192_6224).trans <| (segR (by decide) r_6224_6254).trans <| (segR (by decide) r_6254_6284).trans <| (segR (by decide) r_6284_6312).trans <| (segR (by decide) r_6312_6344).trans <| (segR (by decide) r_6344_6375).trans <| (segR (by decide) r_6375_6404).trans <| (segR (by decide) r_6404_6433).trans <| (segR (by decide) r_6433_6464).trans <| (segR (by decide) r_6464_6495).trans <| (segR (by decide) r_6495_6522).trans <| (segR (by decide) r_6522_6551).trans <| (segR (by decide) r_6551_6582).trans <| segR (by decide) r_6582_6613

end PackLean.D44.Octinoct.KC
