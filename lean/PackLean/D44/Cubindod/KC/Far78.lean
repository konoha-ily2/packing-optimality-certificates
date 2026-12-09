-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f78 of the far segments 78 (v1.0.0 KR/Far78.lean), from the parts KR/Far78_q*.lean.
import PackLean.D44.Cubindod.KR.Far78_q0
import PackLean.D44.Cubindod.KR.Far78_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 70760 から歩 71652 まで（区間 30 本をつないだもの）。 -/
theorem f78 : (toks.drop 70760).foldl (wstepR P sbR) s_70760 = (toks.drop 71652).foldl (wstepR P sbR) s_71652 :=
  (segR (by decide) r_70760_70789).trans <| (segR (by decide) r_70789_70816).trans <| (segR (by decide) r_70816_70847).trans <| (segR (by decide) r_70847_70880).trans <| (segR (by decide) r_70880_70908).trans <| (segR (by decide) r_70908_70938).trans <| (segR (by decide) r_70938_70969).trans <| (segR (by decide) r_70969_70996).trans <| (segR (by decide) r_70996_71025).trans <| (segR (by decide) r_71025_71053).trans <| (segR (by decide) r_71053_71085).trans <| (segR (by decide) r_71085_71118).trans <| (segR (by decide) r_71118_71146).trans <| (segR (by decide) r_71146_71171).trans <| (segR (by decide) r_71171_71202).trans <| (segR (by decide) r_71202_71236).trans <| (segR (by decide) r_71236_71269).trans <| (segR (by decide) r_71269_71298).trans <| (segR (by decide) r_71298_71327).trans <| (segR (by decide) r_71327_71359).trans <| (segR (by decide) r_71359_71389).trans <| (segR (by decide) r_71389_71415).trans <| (segR (by decide) r_71415_71444).trans <| (segR (by decide) r_71444_71476).trans <| (segR (by decide) r_71476_71509).trans <| (segR (by decide) r_71509_71535).trans <| (segR (by decide) r_71535_71563).trans <| (segR (by decide) r_71563_71594).trans <| (segR (by decide) r_71594_71626).trans <| segR (by decide) r_71626_71652

end PackLean.D44.Cubindod.KC
