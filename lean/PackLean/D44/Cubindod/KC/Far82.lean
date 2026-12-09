-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f82 of the far segments 82 (v1.0.0 KR/Far82.lean), from the parts KR/Far82_q*.lean.
import PackLean.D44.Cubindod.KR.Far82_q0
import PackLean.D44.Cubindod.KR.Far82_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 74352 から歩 75248 まで（区間 30 本をつないだもの）。 -/
theorem f82 : (toks.drop 74352).foldl (wstepR P sbR) s_74352 = (toks.drop 75248).foldl (wstepR P sbR) s_75248 :=
  (segR (by decide) r_74352_74386).trans <| (segR (by decide) r_74386_74411).trans <| (segR (by decide) r_74411_74444).trans <| (segR (by decide) r_74444_74473).trans <| (segR (by decide) r_74473_74500).trans <| (segR (by decide) r_74500_74531).trans <| (segR (by decide) r_74531_74564).trans <| (segR (by decide) r_74564_74592).trans <| (segR (by decide) r_74592_74622).trans <| (segR (by decide) r_74622_74653).trans <| (segR (by decide) r_74653_74680).trans <| (segR (by decide) r_74680_74709).trans <| (segR (by decide) r_74709_74737).trans <| (segR (by decide) r_74737_74769).trans <| (segR (by decide) r_74769_74802).trans <| (segR (by decide) r_74802_74830).trans <| (segR (by decide) r_74830_74855).trans <| (segR (by decide) r_74855_74886).trans <| (segR (by decide) r_74886_74920).trans <| (segR (by decide) r_74920_74953).trans <| (segR (by decide) r_74953_74982).trans <| (segR (by decide) r_74982_75011).trans <| (segR (by decide) r_75011_75043).trans <| (segR (by decide) r_75043_75069).trans <| (segR (by decide) r_75069_75100).trans <| (segR (by decide) r_75100_75129).trans <| (segR (by decide) r_75129_75158).trans <| (segR (by decide) r_75158_75194).trans <| (segR (by decide) r_75194_75219).trans <| segR (by decide) r_75219_75248

end PackLean.D44.Cubindod.KC
