-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f54 of the far segments 54 (v1.0.0 KR/Far54.lean), from the parts KR/Far54_q*.lean.
import PackLean.D44.Cubindod.KR.Far54_q0
import PackLean.D44.Cubindod.KR.Far54_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 49149 から歩 50049 まで（区間 30 本をつないだもの）。 -/
theorem f54 : (toks.drop 49149).foldl (wstepR P sbR) s_49149 = (toks.drop 50049).foldl (wstepR P sbR) s_50049 :=
  (segR (by decide) r_49149_49177).trans <| (segR (by decide) r_49177_49206).trans <| (segR (by decide) r_49206_49237).trans <| (segR (by decide) r_49237_49266).trans <| (segR (by decide) r_49266_49295).trans <| (segR (by decide) r_49295_49328).trans <| (segR (by decide) r_49328_49357).trans <| (segR (by decide) r_49357_49386).trans <| (segR (by decide) r_49386_49418).trans <| (segR (by decide) r_49418_49447).trans <| (segR (by decide) r_49447_49479).trans <| (segR (by decide) r_49479_49507).trans <| (segR (by decide) r_49507_49541).trans <| (segR (by decide) r_49541_49572).trans <| (segR (by decide) r_49572_49598).trans <| (segR (by decide) r_49598_49626).trans <| (segR (by decide) r_49626_49656).trans <| (segR (by decide) r_49656_49684).trans <| (segR (by decide) r_49684_49719).trans <| (segR (by decide) r_49719_49752).trans <| (segR (by decide) r_49752_49779).trans <| (segR (by decide) r_49779_49811).trans <| (segR (by decide) r_49811_49841).trans <| (segR (by decide) r_49841_49871).trans <| (segR (by decide) r_49871_49900).trans <| (segR (by decide) r_49900_49932).trans <| (segR (by decide) r_49932_49959).trans <| (segR (by decide) r_49959_49992).trans <| (segR (by decide) r_49992_50020).trans <| segR (by decide) r_50020_50049

end PackLean.D44.Cubindod.KC
