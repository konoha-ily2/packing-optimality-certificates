-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f23 of the far segments 23 (v1.0.0 KR/Far23.lean), from the parts KR/Far23_q*.lean.
import PackLean.D44.Dodindod.KR.Far23_q0
import PackLean.D44.Dodindod.KR.Far23_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 21759 から歩 22662 まで（区間 30 本をつないだもの）。 -/
theorem f23 : (toks.drop 21759).foldl (wstepR P sbR) s_21759 = (toks.drop 22662).foldl (wstepR P sbR) s_22662 :=
  (segR (by decide) r_21759_21790).trans <| (segR (by decide) r_21790_21819).trans <| (segR (by decide) r_21819_21852).trans <| (segR (by decide) r_21852_21879).trans <| (segR (by decide) r_21879_21910).trans <| (segR (by decide) r_21910_21940).trans <| (segR (by decide) r_21940_21971).trans <| (segR (by decide) r_21971_22000).trans <| (segR (by decide) r_22000_22029).trans <| (segR (by decide) r_22029_22060).trans <| (segR (by decide) r_22060_22092).trans <| (segR (by decide) r_22092_22121).trans <| (segR (by decide) r_22121_22150).trans <| (segR (by decide) r_22150_22180).trans <| (segR (by decide) r_22180_22210).trans <| (segR (by decide) r_22210_22238).trans <| (segR (by decide) r_22238_22272).trans <| (segR (by decide) r_22272_22302).trans <| (segR (by decide) r_22302_22331).trans <| (segR (by decide) r_22331_22364).trans <| (segR (by decide) r_22364_22392).trans <| (segR (by decide) r_22392_22422).trans <| (segR (by decide) r_22422_22451).trans <| (segR (by decide) r_22451_22481).trans <| (segR (by decide) r_22481_22512).trans <| (segR (by decide) r_22512_22541).trans <| (segR (by decide) r_22541_22569).trans <| (segR (by decide) r_22569_22601).trans <| (segR (by decide) r_22601_22633).trans <| segR (by decide) r_22633_22662

end PackLean.D44.Dodindod.KC
