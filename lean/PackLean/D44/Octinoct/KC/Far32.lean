-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f32 of the far segments 32 (v1.0.0 KR/Far32.lean), from the parts KR/Far32_q*.lean.
import PackLean.D44.Octinoct.KR.Far32_q0
import PackLean.D44.Octinoct.KR.Far32_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 29581 から歩 30479 まで（区間 30 本をつないだもの）。 -/
theorem f32 : (toks.drop 29581).foldl (wstepR P sbR) s_29581 = (toks.drop 30479).foldl (wstepR P sbR) s_30479 :=
  (segR (by decide) r_29581_29607).trans <| (segR (by decide) r_29607_29639).trans <| (segR (by decide) r_29639_29667).trans <| (segR (by decide) r_29667_29698).trans <| (segR (by decide) r_29698_29728).trans <| (segR (by decide) r_29728_29759).trans <| (segR (by decide) r_29759_29788).trans <| (segR (by decide) r_29788_29817).trans <| (segR (by decide) r_29817_29849).trans <| (segR (by decide) r_29849_29877).trans <| (segR (by decide) r_29877_29908).trans <| (segR (by decide) r_29908_29938).trans <| (segR (by decide) r_29938_29969).trans <| (segR (by decide) r_29969_29998).trans <| (segR (by decide) r_29998_30026).trans <| (segR (by decide) r_30026_30058).trans <| (segR (by decide) r_30058_30089).trans <| (segR (by decide) r_30089_30118).trans <| (segR (by decide) r_30118_30146).trans <| (segR (by decide) r_30146_30177).trans <| (segR (by decide) r_30177_30206).trans <| (segR (by decide) r_30206_30237).trans <| (segR (by decide) r_30237_30268).trans <| (segR (by decide) r_30268_30295).trans <| (segR (by decide) r_30295_30325).trans <| (segR (by decide) r_30325_30360).trans <| (segR (by decide) r_30360_30388).trans <| (segR (by decide) r_30388_30418).trans <| (segR (by decide) r_30418_30450).trans <| segR (by decide) r_30450_30479

end PackLean.D44.Octinoct.KC
