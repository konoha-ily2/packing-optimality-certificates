-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f100 of the far segments 100 (v1.0.0 KR/Far100.lean), from the parts KR/Far100_q*.lean.
import PackLean.D44.Cubindod.KR.Far100_q0
import PackLean.D44.Cubindod.KR.Far100_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 90703 から歩 91591 まで（区間 30 本をつないだもの）。 -/
theorem f100 : (toks.drop 90703).foldl (wstepR P sbR) s_90703 = (toks.drop 91591).foldl (wstepR P sbR) s_91591 :=
  (segR (by decide) r_90703_90733).trans <| (segR (by decide) r_90733_90766).trans <| (segR (by decide) r_90766_90791).trans <| (segR (by decide) r_90791_90817).trans <| (segR (by decide) r_90817_90852).trans <| (segR (by decide) r_90852_90880).trans <| (segR (by decide) r_90880_90913).trans <| (segR (by decide) r_90913_90938).trans <| (segR (by decide) r_90938_90973).trans <| (segR (by decide) r_90973_90999).trans <| (segR (by decide) r_90999_91027).trans <| (segR (by decide) r_91027_91054).trans <| (segR (by decide) r_91054_91089).trans <| (segR (by decide) r_91089_91119).trans <| (segR (by decide) r_91119_91148).trans <| (segR (by decide) r_91148_91177).trans <| (segR (by decide) r_91177_91208).trans <| (segR (by decide) r_91208_91235).trans <| (segR (by decide) r_91235_91262).trans <| (segR (by decide) r_91262_91298).trans <| (segR (by decide) r_91298_91325).trans <| (segR (by decide) r_91325_91356).trans <| (segR (by decide) r_91356_91386).trans <| (segR (by decide) r_91386_91414).trans <| (segR (by decide) r_91414_91442).trans <| (segR (by decide) r_91442_91469).trans <| (segR (by decide) r_91469_91506).trans <| (segR (by decide) r_91506_91534).trans <| (segR (by decide) r_91534_91562).trans <| segR (by decide) r_91562_91591

end PackLean.D44.Cubindod.KC
