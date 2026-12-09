-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f40 of the far segments 40 (v1.0.0 KR/Far40.lean), from the parts KR/Far40_q*.lean.
import PackLean.D44.Cubindod.KR.Far40_q0
import PackLean.D44.Cubindod.KR.Far40_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 36270 から歩 37261 まで（区間 30 本をつないだもの）。 -/
theorem f40 : (toks.drop 36270).foldl (wstepR P sbR) s_36270 = (toks.drop 37261).foldl (wstepR P sbR) s_37261 :=
  (segR (by decide) r_36270_36297).trans <| (segR (by decide) r_36297_36327).trans <| (segR (by decide) r_36327_36358).trans <| (segR (by decide) r_36358_36387).trans <| (segR (by decide) r_36387_36414).trans <| (segR (by decide) r_36414_36444).trans <| (segR (by decide) r_36444_36474).trans <| (segR (by decide) r_36474_36502).trans <| (segR (by decide) r_36502_36530).trans <| (segR (by decide) r_36530_36566).trans <| (segR (by decide) r_36566_36643).trans <| (segR (by decide) r_36643_36680).trans <| (segR (by decide) r_36680_36712).trans <| (segR (by decide) r_36712_36742).trans <| (segR (by decide) r_36742_36779).trans <| (segR (by decide) r_36779_36811).trans <| (segR (by decide) r_36811_36841).trans <| (segR (by decide) r_36841_36872).trans <| (segR (by decide) r_36872_36909).trans <| (segR (by decide) r_36909_36941).trans <| (segR (by decide) r_36941_36971).trans <| (segR (by decide) r_36971_37002).trans <| (segR (by decide) r_37002_37039).trans <| (segR (by decide) r_37039_37071).trans <| (segR (by decide) r_37071_37101).trans <| (segR (by decide) r_37101_37132).trans <| (segR (by decide) r_37132_37169).trans <| (segR (by decide) r_37169_37201).trans <| (segR (by decide) r_37201_37231).trans <| segR (by decide) r_37231_37261

end PackLean.D44.Cubindod.KC
