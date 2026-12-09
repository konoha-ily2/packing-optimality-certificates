-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f112 of the far segments 112 (v1.0.0 KR/Far112.lean), from the parts KR/Far112_q*.lean.
import PackLean.D44.Dodindod.KR.Far112_q0
import PackLean.D44.Dodindod.KR.Far112_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 104533 から歩 105437 まで（区間 30 本をつないだもの）。 -/
theorem f112 : (toks.drop 104533).foldl (wstepR P sbR) s_104533 = (toks.drop 105437).foldl (wstepR P sbR) s_105437 :=
  (segR (by decide) r_104533_104563).trans <| (segR (by decide) r_104563_104595).trans <| (segR (by decide) r_104595_104625).trans <| (segR (by decide) r_104625_104656).trans <| (segR (by decide) r_104656_104685).trans <| (segR (by decide) r_104685_104714).trans <| (segR (by decide) r_104714_104745).trans <| (segR (by decide) r_104745_104773).trans <| (segR (by decide) r_104773_104804).trans <| (segR (by decide) r_104804_104838).trans <| (segR (by decide) r_104838_104868).trans <| (segR (by decide) r_104868_104897).trans <| (segR (by decide) r_104897_104927).trans <| (segR (by decide) r_104927_104959).trans <| (segR (by decide) r_104959_104985).trans <| (segR (by decide) r_104985_105018).trans <| (segR (by decide) r_105018_105047).trans <| (segR (by decide) r_105047_105076).trans <| (segR (by decide) r_105076_105103).trans <| (segR (by decide) r_105103_105134).trans <| (segR (by decide) r_105134_105162).trans <| (segR (by decide) r_105162_105197).trans <| (segR (by decide) r_105197_105223).trans <| (segR (by decide) r_105223_105252).trans <| (segR (by decide) r_105252_105282).trans <| (segR (by decide) r_105282_105314).trans <| (segR (by decide) r_105314_105344).trans <| (segR (by decide) r_105344_105373).trans <| (segR (by decide) r_105373_105402).trans <| segR (by decide) r_105402_105437

end PackLean.D44.Dodindod.KC
