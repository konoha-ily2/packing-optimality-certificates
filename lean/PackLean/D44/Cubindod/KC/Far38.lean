-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f38 of the far segments 38 (v1.0.0 KR/Far38.lean), from the parts KR/Far38_q*.lean.
import PackLean.D44.Cubindod.KR.Far38_q0
import PackLean.D44.Cubindod.KR.Far38_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 34482 から歩 35387 まで（区間 30 本をつないだもの）。 -/
theorem f38 : (toks.drop 34482).foldl (wstepR P sbR) s_34482 = (toks.drop 35387).foldl (wstepR P sbR) s_35387 :=
  (segR (by decide) r_34482_34514).trans <| (segR (by decide) r_34514_34543).trans <| (segR (by decide) r_34543_34572).trans <| (segR (by decide) r_34572_34605).trans <| (segR (by decide) r_34605_34635).trans <| (segR (by decide) r_34635_34666).trans <| (segR (by decide) r_34666_34693).trans <| (segR (by decide) r_34693_34724).trans <| (segR (by decide) r_34724_34755).trans <| (segR (by decide) r_34755_34787).trans <| (segR (by decide) r_34787_34816).trans <| (segR (by decide) r_34816_34844).trans <| (segR (by decide) r_34844_34876).trans <| (segR (by decide) r_34876_34903).trans <| (segR (by decide) r_34903_34936).trans <| (segR (by decide) r_34936_34963).trans <| (segR (by decide) r_34963_34997).trans <| (segR (by decide) r_34997_35024).trans <| (segR (by decide) r_35024_35054).trans <| (segR (by decide) r_35054_35087).trans <| (segR (by decide) r_35087_35115).trans <| (segR (by decide) r_35115_35147).trans <| (segR (by decide) r_35147_35175).trans <| (segR (by decide) r_35175_35204).trans <| (segR (by decide) r_35204_35233).trans <| (segR (by decide) r_35233_35266).trans <| (segR (by decide) r_35266_35296).trans <| (segR (by decide) r_35296_35329).trans <| (segR (by decide) r_35329_35358).trans <| segR (by decide) r_35358_35387

end PackLean.D44.Cubindod.KC
