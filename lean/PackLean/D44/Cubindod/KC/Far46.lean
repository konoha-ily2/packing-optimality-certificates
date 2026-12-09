-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f46 of the far segments 46 (v1.0.0 KR/Far46.lean), from the parts KR/Far46_q*.lean.
import PackLean.D44.Cubindod.KR.Far46_q0
import PackLean.D44.Cubindod.KR.Far46_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 41933 から歩 42835 まで（区間 30 本をつないだもの）。 -/
theorem f46 : (toks.drop 41933).foldl (wstepR P sbR) s_41933 = (toks.drop 42835).foldl (wstepR P sbR) s_42835 :=
  (segR (by decide) r_41933_41964).trans <| (segR (by decide) r_41964_41995).trans <| (segR (by decide) r_41995_42022).trans <| (segR (by decide) r_42022_42054).trans <| (segR (by decide) r_42054_42084).trans <| (segR (by decide) r_42084_42115).trans <| (segR (by decide) r_42115_42144).trans <| (segR (by decide) r_42144_42177).trans <| (segR (by decide) r_42177_42204).trans <| (segR (by decide) r_42204_42234).trans <| (segR (by decide) r_42234_42264).trans <| (segR (by decide) r_42264_42293).trans <| (segR (by decide) r_42293_42325).trans <| (segR (by decide) r_42325_42355).trans <| (segR (by decide) r_42355_42382).trans <| (segR (by decide) r_42382_42414).trans <| (segR (by decide) r_42414_42442).trans <| (segR (by decide) r_42442_42475).trans <| (segR (by decide) r_42475_42504).trans <| (segR (by decide) r_42504_42535).trans <| (segR (by decide) r_42535_42564).trans <| (segR (by decide) r_42564_42593).trans <| (segR (by decide) r_42593_42625).trans <| (segR (by decide) r_42625_42652).trans <| (segR (by decide) r_42652_42680).trans <| (segR (by decide) r_42680_42711).trans <| (segR (by decide) r_42711_42742).trans <| (segR (by decide) r_42742_42771).trans <| (segR (by decide) r_42771_42805).trans <| segR (by decide) r_42805_42835

end PackLean.D44.Cubindod.KC
