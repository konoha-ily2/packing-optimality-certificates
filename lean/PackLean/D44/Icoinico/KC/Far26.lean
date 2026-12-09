-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f26 of the far segments 26 (v1.0.0 KR/Far26.lean), from the parts KR/Far26_q*.lean.
import PackLean.D44.Icoinico.KR.Far26_q0
import PackLean.D44.Icoinico.KR.Far26_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 23605 から歩 24505 まで（区間 30 本をつないだもの）。 -/
theorem f26 : (toks.drop 23605).foldl (wstepR P sbR) s_23605 = (toks.drop 24505).foldl (wstepR P sbR) s_24505 :=
  (segR (by decide) r_23605_23634).trans <| (segR (by decide) r_23634_23666).trans <| (segR (by decide) r_23666_23694).trans <| (segR (by decide) r_23694_23723).trans <| (segR (by decide) r_23723_23754).trans <| (segR (by decide) r_23754_23785).trans <| (segR (by decide) r_23785_23814).trans <| (segR (by decide) r_23814_23843).trans <| (segR (by decide) r_23843_23876).trans <| (segR (by decide) r_23876_23902).trans <| (segR (by decide) r_23902_23932).trans <| (segR (by decide) r_23932_23963).trans <| (segR (by decide) r_23963_23995).trans <| (segR (by decide) r_23995_24025).trans <| (segR (by decide) r_24025_24057).trans <| (segR (by decide) r_24057_24087).trans <| (segR (by decide) r_24087_24115).trans <| (segR (by decide) r_24115_24146).trans <| (segR (by decide) r_24146_24176).trans <| (segR (by decide) r_24176_24206).trans <| (segR (by decide) r_24206_24234).trans <| (segR (by decide) r_24234_24268).trans <| (segR (by decide) r_24268_24296).trans <| (segR (by decide) r_24296_24328).trans <| (segR (by decide) r_24328_24355).trans <| (segR (by decide) r_24355_24388).trans <| (segR (by decide) r_24388_24414).trans <| (segR (by decide) r_24414_24445).trans <| (segR (by decide) r_24445_24477).trans <| segR (by decide) r_24477_24505

end PackLean.D44.Icoinico.KC
