-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f22 of the far segments 22 (v1.0.0 KR/Far22.lean), from the parts KR/Far22_q*.lean.
import PackLean.D44.Octinoct.KR.Far22_q0
import PackLean.D44.Octinoct.KR.Far22_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 20243 から歩 21180 まで（区間 30 本をつないだもの）。 -/
theorem f22 : (toks.drop 20243).foldl (wstepR P sbR) s_20243 = (toks.drop 21180).foldl (wstepR P sbR) s_21180 :=
  (segR (by decide) r_20243_20273).trans <| (segR (by decide) r_20273_20301).trans <| (segR (by decide) r_20301_20333).trans <| (segR (by decide) r_20333_20363).trans <| (segR (by decide) r_20363_20393).trans <| (segR (by decide) r_20393_20422).trans <| (segR (by decide) r_20422_20452).trans <| (segR (by decide) r_20452_20486).trans <| (segR (by decide) r_20486_20515).trans <| (segR (by decide) r_20515_20544).trans <| (segR (by decide) r_20544_20576).trans <| (segR (by decide) r_20576_20607).trans <| (segR (by decide) r_20607_20636).trans <| (segR (by decide) r_20636_20664).trans <| (segR (by decide) r_20664_20695).trans <| (segR (by decide) r_20695_20726).trans <| (segR (by decide) r_20726_20753).trans <| (segR (by decide) r_20753_20785).trans <| (segR (by decide) r_20785_20814).trans <| (segR (by decide) r_20814_20840).trans <| (segR (by decide) r_20840_20876).trans <| (segR (by decide) r_20876_20907).trans <| (segR (by decide) r_20907_20932).trans <| (segR (by decide) r_20932_20964).trans <| (segR (by decide) r_20964_20991).trans <| (segR (by decide) r_20991_21023).trans <| (segR (by decide) r_21023_21072).trans <| (segR (by decide) r_21072_21106).trans <| (segR (by decide) r_21106_21137).trans <| segR (by decide) r_21137_21180

end PackLean.D44.Octinoct.KC
