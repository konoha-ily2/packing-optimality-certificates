-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f73 of the far segments 73 (v1.0.0 KR/Far73.lean), from the parts KR/Far73_q*.lean.
import PackLean.D44.Icoinico.KR.Far73_q0
import PackLean.D44.Icoinico.KR.Far73_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 66616 から歩 67597 まで（区間 30 本をつないだもの）。 -/
theorem f73 : (toks.drop 66616).foldl (wstepR P sbR) s_66616 = (toks.drop 67597).foldl (wstepR P sbR) s_67597 :=
  (segR (by decide) r_66616_66649).trans <| (segR (by decide) r_66649_66677).trans <| (segR (by decide) r_66677_66709).trans <| (segR (by decide) r_66709_66738).trans <| (segR (by decide) r_66738_66771).trans <| (segR (by decide) r_66771_66802).trans <| (segR (by decide) r_66802_66836).trans <| (segR (by decide) r_66836_66870).trans <| (segR (by decide) r_66870_66912).trans <| (segR (by decide) r_66912_66950).trans <| (segR (by decide) r_66950_66985).trans <| (segR (by decide) r_66985_67042).trans <| (segR (by decide) r_67042_67071).trans <| (segR (by decide) r_67071_67101).trans <| (segR (by decide) r_67101_67130).trans <| (segR (by decide) r_67130_67158).trans <| (segR (by decide) r_67158_67190).trans <| (segR (by decide) r_67190_67219).trans <| (segR (by decide) r_67219_67247).trans <| (segR (by decide) r_67247_67276).trans <| (segR (by decide) r_67276_67306).trans <| (segR (by decide) r_67306_67336).trans <| (segR (by decide) r_67336_67366).trans <| (segR (by decide) r_67366_67396).trans <| (segR (by decide) r_67396_67429).trans <| (segR (by decide) r_67429_67456).trans <| (segR (by decide) r_67456_67491).trans <| (segR (by decide) r_67491_67530).trans <| (segR (by decide) r_67530_67562).trans <| segR (by decide) r_67562_67597

end PackLean.D44.Icoinico.KC
