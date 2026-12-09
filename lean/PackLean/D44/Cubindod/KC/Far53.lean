-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f53 of the far segments 53 (v1.0.0 KR/Far53.lean), from the parts KR/Far53_q*.lean.
import PackLean.D44.Cubindod.KR.Far53_q0
import PackLean.D44.Cubindod.KR.Far53_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 48244 から歩 49149 まで（区間 30 本をつないだもの）。 -/
theorem f53 : (toks.drop 48244).foldl (wstepR P sbR) s_48244 = (toks.drop 49149).foldl (wstepR P sbR) s_49149 :=
  (segR (by decide) r_48244_48275).trans <| (segR (by decide) r_48275_48305).trans <| (segR (by decide) r_48305_48336).trans <| (segR (by decide) r_48336_48367).trans <| (segR (by decide) r_48367_48396).trans <| (segR (by decide) r_48396_48423).trans <| (segR (by decide) r_48423_48456).trans <| (segR (by decide) r_48456_48485).trans <| (segR (by decide) r_48485_48514).trans <| (segR (by decide) r_48514_48544).trans <| (segR (by decide) r_48544_48576).trans <| (segR (by decide) r_48576_48607).trans <| (segR (by decide) r_48607_48638).trans <| (segR (by decide) r_48638_48665).trans <| (segR (by decide) r_48665_48697).trans <| (segR (by decide) r_48697_48729).trans <| (segR (by decide) r_48729_48754).trans <| (segR (by decide) r_48754_48787).trans <| (segR (by decide) r_48787_48813).trans <| (segR (by decide) r_48813_48842).trans <| (segR (by decide) r_48842_48876).trans <| (segR (by decide) r_48876_48908).trans <| (segR (by decide) r_48908_48940).trans <| (segR (by decide) r_48940_48966).trans <| (segR (by decide) r_48966_49000).trans <| (segR (by decide) r_49000_49029).trans <| (segR (by decide) r_49029_49059).trans <| (segR (by decide) r_49059_49088).trans <| (segR (by decide) r_49088_49118).trans <| segR (by decide) r_49118_49149

end PackLean.D44.Cubindod.KC
