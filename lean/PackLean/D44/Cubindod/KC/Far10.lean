-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f10 of the far segments 10 (v1.0.0 KR/Far10.lean), from the parts KR/Far10_q*.lean.
import PackLean.D44.Cubindod.KR.Far10_q0
import PackLean.D44.Cubindod.KR.Far10_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 9099 から歩 9998 まで（区間 30 本をつないだもの）。 -/
theorem f10 : (toks.drop 9099).foldl (wstepR P sbR) s_9099 = (toks.drop 9998).foldl (wstepR P sbR) s_9998 :=
  (segR (by decide) r_9099_9128).trans <| (segR (by decide) r_9128_9157).trans <| (segR (by decide) r_9157_9189).trans <| (segR (by decide) r_9189_9217).trans <| (segR (by decide) r_9217_9248).trans <| (segR (by decide) r_9248_9278).trans <| (segR (by decide) r_9278_9308).trans <| (segR (by decide) r_9308_9337).trans <| (segR (by decide) r_9337_9366).trans <| (segR (by decide) r_9366_9397).trans <| (segR (by decide) r_9397_9428).trans <| (segR (by decide) r_9428_9460).trans <| (segR (by decide) r_9460_9491).trans <| (segR (by decide) r_9491_9519).trans <| (segR (by decide) r_9519_9549).trans <| (segR (by decide) r_9549_9578).trans <| (segR (by decide) r_9578_9611).trans <| (segR (by decide) r_9611_9640).trans <| (segR (by decide) r_9640_9669).trans <| (segR (by decide) r_9669_9700).trans <| (segR (by decide) r_9700_9731).trans <| (segR (by decide) r_9731_9756).trans <| (segR (by decide) r_9756_9788).trans <| (segR (by decide) r_9788_9818).trans <| (segR (by decide) r_9818_9849).trans <| (segR (by decide) r_9849_9879).trans <| (segR (by decide) r_9879_9910).trans <| (segR (by decide) r_9910_9939).trans <| (segR (by decide) r_9939_9972).trans <| segR (by decide) r_9972_9998

end PackLean.D44.Cubindod.KC
