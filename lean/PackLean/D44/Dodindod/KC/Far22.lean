-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f22 of the far segments 22 (v1.0.0 KR/Far22.lean), from the parts KR/Far22_q*.lean.
import PackLean.D44.Dodindod.KR.Far22_q0
import PackLean.D44.Dodindod.KR.Far22_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 20840 から歩 21759 まで（区間 30 本をつないだもの）。 -/
theorem f22 : (toks.drop 20840).foldl (wstepR P sbR) s_20840 = (toks.drop 21759).foldl (wstepR P sbR) s_21759 :=
  (segR (by decide) r_20840_20874).trans <| (segR (by decide) r_20874_20900).trans <| (segR (by decide) r_20900_20928).trans <| (segR (by decide) r_20928_20956).trans <| (segR (by decide) r_20956_20987).trans <| (segR (by decide) r_20987_21020).trans <| (segR (by decide) r_21020_21045).trans <| (segR (by decide) r_21045_21076).trans <| (segR (by decide) r_21076_21106).trans <| (segR (by decide) r_21106_21142).trans <| (segR (by decide) r_21142_21171).trans <| (segR (by decide) r_21171_21203).trans <| (segR (by decide) r_21203_21229).trans <| (segR (by decide) r_21229_21261).trans <| (segR (by decide) r_21261_21288).trans <| (segR (by decide) r_21288_21321).trans <| (segR (by decide) r_21321_21350).trans <| (segR (by decide) r_21350_21382).trans <| (segR (by decide) r_21382_21415).trans <| (segR (by decide) r_21415_21446).trans <| (segR (by decide) r_21446_21472).trans <| (segR (by decide) r_21472_21503).trans <| (segR (by decide) r_21503_21536).trans <| (segR (by decide) r_21536_21570).trans <| (segR (by decide) r_21570_21604).trans <| (segR (by decide) r_21604_21632).trans <| (segR (by decide) r_21632_21662).trans <| (segR (by decide) r_21662_21692).trans <| (segR (by decide) r_21692_21732).trans <| segR (by decide) r_21732_21759

end PackLean.D44.Dodindod.KC
