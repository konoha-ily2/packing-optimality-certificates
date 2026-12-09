-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f23 of the far segments 23 (v1.0.0 KR/Far23.lean), from the parts KR/Far23_q*.lean.
import PackLean.D44.Cubindod.KR.Far23_q0
import PackLean.D44.Cubindod.KR.Far23_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 20876 から歩 21780 まで（区間 30 本をつないだもの）。 -/
theorem f23 : (toks.drop 20876).foldl (wstepR P sbR) s_20876 = (toks.drop 21780).foldl (wstepR P sbR) s_21780 :=
  (segR (by decide) r_20876_20910).trans <| (segR (by decide) r_20910_20939).trans <| (segR (by decide) r_20939_20968).trans <| (segR (by decide) r_20968_21000).trans <| (segR (by decide) r_21000_21030).trans <| (segR (by decide) r_21030_21061).trans <| (segR (by decide) r_21061_21088).trans <| (segR (by decide) r_21088_21117).trans <| (segR (by decide) r_21117_21147).trans <| (segR (by decide) r_21147_21174).trans <| (segR (by decide) r_21174_21207).trans <| (segR (by decide) r_21207_21235).trans <| (segR (by decide) r_21235_21270).trans <| (segR (by decide) r_21270_21300).trans <| (segR (by decide) r_21300_21331).trans <| (segR (by decide) r_21331_21358).trans <| (segR (by decide) r_21358_21393).trans <| (segR (by decide) r_21393_21419).trans <| (segR (by decide) r_21419_21448).trans <| (segR (by decide) r_21448_21480).trans <| (segR (by decide) r_21480_21510).trans <| (segR (by decide) r_21510_21541).trans <| (segR (by decide) r_21541_21569).trans <| (segR (by decide) r_21569_21598).trans <| (segR (by decide) r_21598_21630).trans <| (segR (by decide) r_21630_21656).trans <| (segR (by decide) r_21656_21690).trans <| (segR (by decide) r_21690_21716).trans <| (segR (by decide) r_21716_21750).trans <| segR (by decide) r_21750_21780

end PackLean.D44.Cubindod.KC
