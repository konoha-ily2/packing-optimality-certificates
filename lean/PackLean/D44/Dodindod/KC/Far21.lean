-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f21 of the far segments 21 (v1.0.0 KR/Far21.lean), from the parts KR/Far21_q*.lean.
import PackLean.D44.Dodindod.KR.Far21_q0
import PackLean.D44.Dodindod.KR.Far21_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 19920 から歩 20840 まで（区間 30 本をつないだもの）。 -/
theorem f21 : (toks.drop 19920).foldl (wstepR P sbR) s_19920 = (toks.drop 20840).foldl (wstepR P sbR) s_20840 :=
  (segR (by decide) r_19920_19946).trans <| (segR (by decide) r_19946_19976).trans <| (segR (by decide) r_19976_20007).trans <| (segR (by decide) r_20007_20033).trans <| (segR (by decide) r_20033_20075).trans <| (segR (by decide) r_20075_20108).trans <| (segR (by decide) r_20108_20146).trans <| (segR (by decide) r_20146_20180).trans <| (segR (by decide) r_20180_20209).trans <| (segR (by decide) r_20209_20240).trans <| (segR (by decide) r_20240_20270).trans <| (segR (by decide) r_20270_20301).trans <| (segR (by decide) r_20301_20331).trans <| (segR (by decide) r_20331_20361).trans <| (segR (by decide) r_20361_20390).trans <| (segR (by decide) r_20390_20422).trans <| (segR (by decide) r_20422_20449).trans <| (segR (by decide) r_20449_20481).trans <| (segR (by decide) r_20481_20509).trans <| (segR (by decide) r_20509_20536).trans <| (segR (by decide) r_20536_20568).trans <| (segR (by decide) r_20568_20600).trans <| (segR (by decide) r_20600_20631).trans <| (segR (by decide) r_20631_20661).trans <| (segR (by decide) r_20661_20693).trans <| (segR (by decide) r_20693_20721).trans <| (segR (by decide) r_20721_20750).trans <| (segR (by decide) r_20750_20781).trans <| (segR (by decide) r_20781_20807).trans <| segR (by decide) r_20807_20840

end PackLean.D44.Dodindod.KC
