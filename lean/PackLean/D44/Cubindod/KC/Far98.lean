-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f98 of the far segments 98 (v1.0.0 KR/Far98.lean), from the parts KR/Far98_q*.lean.
import PackLean.D44.Cubindod.KR.Far98_q0
import PackLean.D44.Cubindod.KR.Far98_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 88930 から歩 89817 まで（区間 30 本をつないだもの）。 -/
theorem f98 : (toks.drop 88930).foldl (wstepR P sbR) s_88930 = (toks.drop 89817).foldl (wstepR P sbR) s_89817 :=
  (segR (by decide) r_88930_88959).trans <| (segR (by decide) r_88959_88985).trans <| (segR (by decide) r_88985_89021).trans <| (segR (by decide) r_89021_89050).trans <| (segR (by decide) r_89050_89078).trans <| (segR (by decide) r_89078_89108).trans <| (segR (by decide) r_89108_89134).trans <| (segR (by decide) r_89134_89161).trans <| (segR (by decide) r_89161_89197).trans <| (segR (by decide) r_89197_89224).trans <| (segR (by decide) r_89224_89255).trans <| (segR (by decide) r_89255_89286).trans <| (segR (by decide) r_89286_89312).trans <| (segR (by decide) r_89312_89341).trans <| (segR (by decide) r_89341_89374).trans <| (segR (by decide) r_89374_89404).trans <| (segR (by decide) r_89404_89431).trans <| (segR (by decide) r_89431_89459).trans <| (segR (by decide) r_89459_89490).trans <| (segR (by decide) r_89490_89518).trans <| (segR (by decide) r_89518_89545).trans <| (segR (by decide) r_89545_89579).trans <| (segR (by decide) r_89579_89610).trans <| (segR (by decide) r_89610_89638).trans <| (segR (by decide) r_89638_89664).trans <| (segR (by decide) r_89664_89697).trans <| (segR (by decide) r_89697_89725).trans <| (segR (by decide) r_89725_89752).trans <| (segR (by decide) r_89752_89787).trans <| segR (by decide) r_89787_89817

end PackLean.D44.Cubindod.KC
