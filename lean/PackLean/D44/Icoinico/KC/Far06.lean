-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f06 of the far segments 06 (v1.0.0 KR/Far06.lean), from the parts KR/Far06_q*.lean.
import PackLean.D44.Icoinico.KR.Far06_q0
import PackLean.D44.Icoinico.KR.Far06_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 5602 から歩 6506 まで（区間 30 本をつないだもの）。 -/
theorem f06 : (toks.drop 5602).foldl (wstepR P sbR) s_5602 = (toks.drop 6506).foldl (wstepR P sbR) s_6506 :=
  (segR (by decide) r_5602_5634).trans <| (segR (by decide) r_5634_5665).trans <| (segR (by decide) r_5665_5695).trans <| (segR (by decide) r_5695_5724).trans <| (segR (by decide) r_5724_5754).trans <| (segR (by decide) r_5754_5784).trans <| (segR (by decide) r_5784_5812).trans <| (segR (by decide) r_5812_5845).trans <| (segR (by decide) r_5845_5876).trans <| (segR (by decide) r_5876_5906).trans <| (segR (by decide) r_5906_5936).trans <| (segR (by decide) r_5936_5967).trans <| (segR (by decide) r_5967_5995).trans <| (segR (by decide) r_5995_6025).trans <| (segR (by decide) r_6025_6057).trans <| (segR (by decide) r_6057_6084).trans <| (segR (by decide) r_6084_6116).trans <| (segR (by decide) r_6116_6149).trans <| (segR (by decide) r_6149_6176).trans <| (segR (by decide) r_6176_6207).trans <| (segR (by decide) r_6207_6235).trans <| (segR (by decide) r_6235_6266).trans <| (segR (by decide) r_6266_6295).trans <| (segR (by decide) r_6295_6325).trans <| (segR (by decide) r_6325_6354).trans <| (segR (by decide) r_6354_6387).trans <| (segR (by decide) r_6387_6417).trans <| (segR (by decide) r_6417_6445).trans <| (segR (by decide) r_6445_6477).trans <| segR (by decide) r_6477_6506

end PackLean.D44.Icoinico.KC
