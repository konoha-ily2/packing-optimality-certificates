-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f08 of the far segments 08 (v1.0.0 KR/Far08.lean), from the parts KR/Far08_q*.lean.
import PackLean.D44.Dodindod.KR.Far08_q0
import PackLean.D44.Dodindod.KR.Far08_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 7706 から歩 8606 まで（区間 30 本をつないだもの）。 -/
theorem f08 : (toks.drop 7706).foldl (wstepR P sbR) s_7706 = (toks.drop 8606).foldl (wstepR P sbR) s_8606 :=
  (segR (by decide) r_7706_7735).trans <| (segR (by decide) r_7735_7766).trans <| (segR (by decide) r_7766_7794).trans <| (segR (by decide) r_7794_7825).trans <| (segR (by decide) r_7825_7854).trans <| (segR (by decide) r_7854_7885).trans <| (segR (by decide) r_7885_7915).trans <| (segR (by decide) r_7915_7943).trans <| (segR (by decide) r_7943_7976).trans <| (segR (by decide) r_7976_8006).trans <| (segR (by decide) r_8006_8037).trans <| (segR (by decide) r_8037_8066).trans <| (segR (by decide) r_8066_8095).trans <| (segR (by decide) r_8095_8124).trans <| (segR (by decide) r_8124_8157).trans <| (segR (by decide) r_8157_8186).trans <| (segR (by decide) r_8186_8213).trans <| (segR (by decide) r_8213_8246).trans <| (segR (by decide) r_8246_8276).trans <| (segR (by decide) r_8276_8305).trans <| (segR (by decide) r_8305_8336).trans <| (segR (by decide) r_8336_8364).trans <| (segR (by decide) r_8364_8395).trans <| (segR (by decide) r_8395_8426).trans <| (segR (by decide) r_8426_8453).trans <| (segR (by decide) r_8453_8487).trans <| (segR (by decide) r_8487_8518).trans <| (segR (by decide) r_8518_8546).trans <| (segR (by decide) r_8546_8577).trans <| segR (by decide) r_8577_8606

end PackLean.D44.Dodindod.KC
