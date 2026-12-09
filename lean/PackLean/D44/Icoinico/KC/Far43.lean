-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f43 of the far segments 43 (v1.0.0 KR/Far43.lean), from the parts KR/Far43_q*.lean.
import PackLean.D44.Icoinico.KR.Far43_q0
import PackLean.D44.Icoinico.KR.Far43_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 39032 から歩 40090 まで（区間 30 本をつないだもの）。 -/
theorem f43 : (toks.drop 39032).foldl (wstepR P sbR) s_39032 = (toks.drop 40090).foldl (wstepR P sbR) s_40090 :=
  (segR (by decide) r_39032_39059).trans <| (segR (by decide) r_39059_39088).trans <| (segR (by decide) r_39088_39118).trans <| (segR (by decide) r_39118_39160).trans <| (segR (by decide) r_39160_39186).trans <| (segR (by decide) r_39186_39214).trans <| (segR (by decide) r_39214_39242).trans <| (segR (by decide) r_39242_39270).trans <| (segR (by decide) r_39270_39297).trans <| (segR (by decide) r_39297_39324).trans <| (segR (by decide) r_39324_39364).trans <| (segR (by decide) r_39364_39395).trans <| (segR (by decide) r_39395_39445).trans <| (segR (by decide) r_39445_39495).trans <| (segR (by decide) r_39495_39532).trans <| (segR (by decide) r_39532_39559).trans <| (segR (by decide) r_39559_39594).trans <| (segR (by decide) r_39594_39646).trans <| (segR (by decide) r_39646_39697).trans <| (segR (by decide) r_39697_39744).trans <| (segR (by decide) r_39744_39784).trans <| (segR (by decide) r_39784_39828).trans <| (segR (by decide) r_39828_39866).trans <| (segR (by decide) r_39866_39895).trans <| (segR (by decide) r_39895_39926).trans <| (segR (by decide) r_39926_39956).trans <| (segR (by decide) r_39956_39988).trans <| (segR (by decide) r_39988_40015).trans <| (segR (by decide) r_40015_40058).trans <| segR (by decide) r_40058_40090

end PackLean.D44.Icoinico.KC
