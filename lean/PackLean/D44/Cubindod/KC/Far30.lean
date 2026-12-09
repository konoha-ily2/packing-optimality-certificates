-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f30 of the far segments 30 (v1.0.0 KR/Far30.lean), from the parts KR/Far30_q*.lean.
import PackLean.D44.Cubindod.KR.Far30_q0
import PackLean.D44.Cubindod.KR.Far30_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 27268 から歩 28168 まで（区間 30 本をつないだもの）。 -/
theorem f30 : (toks.drop 27268).foldl (wstepR P sbR) s_27268 = (toks.drop 28168).foldl (wstepR P sbR) s_28168 :=
  (segR (by decide) r_27268_27297).trans <| (segR (by decide) r_27297_27329).trans <| (segR (by decide) r_27329_27359).trans <| (segR (by decide) r_27359_27387).trans <| (segR (by decide) r_27387_27417).trans <| (segR (by decide) r_27417_27446).trans <| (segR (by decide) r_27446_27478).trans <| (segR (by decide) r_27478_27511).trans <| (segR (by decide) r_27511_27538).trans <| (segR (by decide) r_27538_27568).trans <| (segR (by decide) r_27568_27600).trans <| (segR (by decide) r_27600_27630).trans <| (segR (by decide) r_27630_27658).trans <| (segR (by decide) r_27658_27688).trans <| (segR (by decide) r_27688_27721).trans <| (segR (by decide) r_27721_27747).trans <| (segR (by decide) r_27747_27776).trans <| (segR (by decide) r_27776_27808).trans <| (segR (by decide) r_27808_27840).trans <| (segR (by decide) r_27840_27870).trans <| (segR (by decide) r_27870_27898).trans <| (segR (by decide) r_27898_27930).trans <| (segR (by decide) r_27930_27961).trans <| (segR (by decide) r_27961_27989).trans <| (segR (by decide) r_27989_28021).trans <| (segR (by decide) r_28021_28051).trans <| (segR (by decide) r_28051_28081).trans <| (segR (by decide) r_28081_28111).trans <| (segR (by decide) r_28111_28141).trans <| segR (by decide) r_28141_28168

end PackLean.D44.Cubindod.KC
