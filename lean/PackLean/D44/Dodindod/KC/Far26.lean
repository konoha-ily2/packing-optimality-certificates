-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f26 of the far segments 26 (v1.0.0 KR/Far26.lean), from the parts KR/Far26_q*.lean.
import PackLean.D44.Dodindod.KR.Far26_q0
import PackLean.D44.Dodindod.KR.Far26_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 24463 から歩 25355 まで（区間 30 本をつないだもの）。 -/
theorem f26 : (toks.drop 24463).foldl (wstepR P sbR) s_24463 = (toks.drop 25355).foldl (wstepR P sbR) s_25355 :=
  (segR (by decide) r_24463_24493).trans <| (segR (by decide) r_24493_24522).trans <| (segR (by decide) r_24522_24554).trans <| (segR (by decide) r_24554_24584).trans <| (segR (by decide) r_24584_24614).trans <| (segR (by decide) r_24614_24641).trans <| (segR (by decide) r_24641_24671).trans <| (segR (by decide) r_24671_24704).trans <| (segR (by decide) r_24704_24732).trans <| (segR (by decide) r_24732_24761).trans <| (segR (by decide) r_24761_24789).trans <| (segR (by decide) r_24789_24817).trans <| (segR (by decide) r_24817_24851).trans <| (segR (by decide) r_24851_24879).trans <| (segR (by decide) r_24879_24906).trans <| (segR (by decide) r_24906_24942).trans <| (segR (by decide) r_24942_24972).trans <| (segR (by decide) r_24972_25003).trans <| (segR (by decide) r_25003_25034).trans <| (segR (by decide) r_25034_25060).trans <| (segR (by decide) r_25060_25090).trans <| (segR (by decide) r_25090_25122).trans <| (segR (by decide) r_25122_25149).trans <| (segR (by decide) r_25149_25177).trans <| (segR (by decide) r_25177_25209).trans <| (segR (by decide) r_25209_25239).trans <| (segR (by decide) r_25239_25267).trans <| (segR (by decide) r_25267_25300).trans <| (segR (by decide) r_25300_25331).trans <| segR (by decide) r_25331_25355

end PackLean.D44.Dodindod.KC
