-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f61 of the far segments 61 (v1.0.0 KR/Far61.lean), from the parts KR/Far61_q*.lean.
import PackLean.D44.Icoinico.KR.Far61_q0
import PackLean.D44.Icoinico.KR.Far61_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 55820 から歩 56722 まで（区間 30 本をつないだもの）。 -/
theorem f61 : (toks.drop 55820).foldl (wstepR P sbR) s_55820 = (toks.drop 56722).foldl (wstepR P sbR) s_56722 :=
  (segR (by decide) r_55820_55855).trans <| (segR (by decide) r_55855_55881).trans <| (segR (by decide) r_55881_55913).trans <| (segR (by decide) r_55913_55939).trans <| (segR (by decide) r_55939_55970).trans <| (segR (by decide) r_55970_56000).trans <| (segR (by decide) r_56000_56034).trans <| (segR (by decide) r_56034_56061).trans <| (segR (by decide) r_56061_56089).trans <| (segR (by decide) r_56089_56121).trans <| (segR (by decide) r_56121_56151).trans <| (segR (by decide) r_56151_56180).trans <| (segR (by decide) r_56180_56210).trans <| (segR (by decide) r_56210_56236).trans <| (segR (by decide) r_56236_56269).trans <| (segR (by decide) r_56269_56298).trans <| (segR (by decide) r_56298_56329).trans <| (segR (by decide) r_56329_56360).trans <| (segR (by decide) r_56360_56387).trans <| (segR (by decide) r_56387_56416).trans <| (segR (by decide) r_56416_56452).trans <| (segR (by decide) r_56452_56479).trans <| (segR (by decide) r_56479_56512).trans <| (segR (by decide) r_56512_56540).trans <| (segR (by decide) r_56540_56571).trans <| (segR (by decide) r_56571_56600).trans <| (segR (by decide) r_56600_56628).trans <| (segR (by decide) r_56628_56660).trans <| (segR (by decide) r_56660_56691).trans <| segR (by decide) r_56691_56722

end PackLean.D44.Icoinico.KC
