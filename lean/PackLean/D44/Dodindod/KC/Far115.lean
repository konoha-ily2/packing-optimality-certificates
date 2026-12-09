-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f115 of the far segments 115 (v1.0.0 KR/Far115.lean), from the parts KR/Far115_q*.lean.
import PackLean.D44.Dodindod.KR.Far115_q0
import PackLean.D44.Dodindod.KR.Far115_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 107227 から歩 108174 まで（区間 30 本をつないだもの）。 -/
theorem f115 : (toks.drop 107227).foldl (wstepR P sbR) s_107227 = (toks.drop 108174).foldl (wstepR P sbR) s_108174 :=
  (segR (by decide) r_107227_107258).trans <| (segR (by decide) r_107258_107287).trans <| (segR (by decide) r_107287_107319).trans <| (segR (by decide) r_107319_107350).trans <| (segR (by decide) r_107350_107380).trans <| (segR (by decide) r_107380_107416).trans <| (segR (by decide) r_107416_107446).trans <| (segR (by decide) r_107446_107481).trans <| (segR (by decide) r_107481_107513).trans <| (segR (by decide) r_107513_107548).trans <| (segR (by decide) r_107548_107581).trans <| (segR (by decide) r_107581_107611).trans <| (segR (by decide) r_107611_107642).trans <| (segR (by decide) r_107642_107672).trans <| (segR (by decide) r_107672_107700).trans <| (segR (by decide) r_107700_107733).trans <| (segR (by decide) r_107733_107762).trans <| (segR (by decide) r_107762_107791).trans <| (segR (by decide) r_107791_107825).trans <| (segR (by decide) r_107825_107854).trans <| (segR (by decide) r_107854_107888).trans <| (segR (by decide) r_107888_107917).trans <| (segR (by decide) r_107917_107947).trans <| (segR (by decide) r_107947_107976).trans <| (segR (by decide) r_107976_108004).trans <| (segR (by decide) r_108004_108037).trans <| (segR (by decide) r_108037_108074).trans <| (segR (by decide) r_108074_108111).trans <| (segR (by decide) r_108111_108146).trans <| segR (by decide) r_108146_108174

end PackLean.D44.Dodindod.KC
