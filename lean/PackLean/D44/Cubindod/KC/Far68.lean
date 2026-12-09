-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f68 of the far segments 68 (v1.0.0 KR/Far68.lean), from the parts KR/Far68_q*.lean.
import PackLean.D44.Cubindod.KR.Far68_q0
import PackLean.D44.Cubindod.KR.Far68_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 61771 から歩 62668 まで（区間 30 本をつないだもの）。 -/
theorem f68 : (toks.drop 61771).foldl (wstepR P sbR) s_61771 = (toks.drop 62668).foldl (wstepR P sbR) s_62668 :=
  (segR (by decide) r_61771_61801).trans <| (segR (by decide) r_61801_61833).trans <| (segR (by decide) r_61833_61861).trans <| (segR (by decide) r_61861_61891).trans <| (segR (by decide) r_61891_61919).trans <| (segR (by decide) r_61919_61955).trans <| (segR (by decide) r_61955_61981).trans <| (segR (by decide) r_61981_62012).trans <| (segR (by decide) r_62012_62042).trans <| (segR (by decide) r_62042_62070).trans <| (segR (by decide) r_62070_62101).trans <| (segR (by decide) r_62101_62132).trans <| (segR (by decide) r_62132_62161).trans <| (segR (by decide) r_62161_62190).trans <| (segR (by decide) r_62190_62218).trans <| (segR (by decide) r_62218_62248).trans <| (segR (by decide) r_62248_62280).trans <| (segR (by decide) r_62280_62311).trans <| (segR (by decide) r_62311_62341).trans <| (segR (by decide) r_62341_62374).trans <| (segR (by decide) r_62374_62404).trans <| (segR (by decide) r_62404_62432).trans <| (segR (by decide) r_62432_62461).trans <| (segR (by decide) r_62461_62492).trans <| (segR (by decide) r_62492_62522).trans <| (segR (by decide) r_62522_62551).trans <| (segR (by decide) r_62551_62582).trans <| (segR (by decide) r_62582_62614).trans <| (segR (by decide) r_62614_62643).trans <| segR (by decide) r_62643_62668

end PackLean.D44.Cubindod.KC
