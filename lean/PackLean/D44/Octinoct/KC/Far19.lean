-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f19 of the far segments 19 (v1.0.0 KR/Far19.lean), from the parts KR/Far19_q*.lean.
import PackLean.D44.Octinoct.KR.Far19_q0
import PackLean.D44.Octinoct.KR.Far19_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 17548 から歩 18446 まで（区間 30 本をつないだもの）。 -/
theorem f19 : (toks.drop 17548).foldl (wstepR P sbR) s_17548 = (toks.drop 18446).foldl (wstepR P sbR) s_18446 :=
  (segR (by decide) r_17548_17583).trans <| (segR (by decide) r_17583_17606).trans <| (segR (by decide) r_17606_17639).trans <| (segR (by decide) r_17639_17668).trans <| (segR (by decide) r_17668_17700).trans <| (segR (by decide) r_17700_17728).trans <| (segR (by decide) r_17728_17760).trans <| (segR (by decide) r_17760_17790).trans <| (segR (by decide) r_17790_17817).trans <| (segR (by decide) r_17817_17849).trans <| (segR (by decide) r_17849_17877).trans <| (segR (by decide) r_17877_17906).trans <| (segR (by decide) r_17906_17934).trans <| (segR (by decide) r_17934_17963).trans <| (segR (by decide) r_17963_17998).trans <| (segR (by decide) r_17998_18029).trans <| (segR (by decide) r_18029_18056).trans <| (segR (by decide) r_18056_18087).trans <| (segR (by decide) r_18087_18117).trans <| (segR (by decide) r_18117_18148).trans <| (segR (by decide) r_18148_18180).trans <| (segR (by decide) r_18180_18208).trans <| (segR (by decide) r_18208_18237).trans <| (segR (by decide) r_18237_18267).trans <| (segR (by decide) r_18267_18296).trans <| (segR (by decide) r_18296_18325).trans <| (segR (by decide) r_18325_18357).trans <| (segR (by decide) r_18357_18390).trans <| (segR (by decide) r_18390_18416).trans <| segR (by decide) r_18416_18446

end PackLean.D44.Octinoct.KC
