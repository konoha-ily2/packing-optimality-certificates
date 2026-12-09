-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f40 of the far segments 40 (v1.0.0 KR/Far40.lean), from the parts KR/Far40_q*.lean.
import PackLean.D44.Icoinico.KR.Far40_q0
import PackLean.D44.Icoinico.KR.Far40_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 36207 から歩 37158 まで（区間 30 本をつないだもの）。 -/
theorem f40 : (toks.drop 36207).foldl (wstepR P sbR) s_36207 = (toks.drop 37158).foldl (wstepR P sbR) s_37158 :=
  (segR (by decide) r_36207_36232).trans <| (segR (by decide) r_36232_36266).trans <| (segR (by decide) r_36266_36292).trans <| (segR (by decide) r_36292_36327).trans <| (segR (by decide) r_36327_36358).trans <| (segR (by decide) r_36358_36384).trans <| (segR (by decide) r_36384_36415).trans <| (segR (by decide) r_36415_36444).trans <| (segR (by decide) r_36444_36473).trans <| (segR (by decide) r_36473_36503).trans <| (segR (by decide) r_36503_36533).trans <| (segR (by decide) r_36533_36562).trans <| (segR (by decide) r_36562_36594).trans <| (segR (by decide) r_36594_36623).trans <| (segR (by decide) r_36623_36650).trans <| (segR (by decide) r_36650_36681).trans <| (segR (by decide) r_36681_36708).trans <| (segR (by decide) r_36708_36740).trans <| (segR (by decide) r_36740_36772).trans <| (segR (by decide) r_36772_36815).trans <| (segR (by decide) r_36815_36858).trans <| (segR (by decide) r_36858_36890).trans <| (segR (by decide) r_36890_36932).trans <| (segR (by decide) r_36932_36961).trans <| (segR (by decide) r_36961_37009).trans <| (segR (by decide) r_37009_37038).trans <| (segR (by decide) r_37038_37068).trans <| (segR (by decide) r_37068_37099).trans <| (segR (by decide) r_37099_37129).trans <| segR (by decide) r_37129_37158

end PackLean.D44.Icoinico.KC
