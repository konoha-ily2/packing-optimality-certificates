-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f89 of the far segments 89 (v1.0.0 KR/Far89.lean), from the parts KR/Far89_q*.lean.
import PackLean.D44.Cubindod.KR.Far89_q0
import PackLean.D44.Cubindod.KR.Far89_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 80643 から歩 81540 まで（区間 30 本をつないだもの）。 -/
theorem f89 : (toks.drop 80643).foldl (wstepR P sbR) s_80643 = (toks.drop 81540).foldl (wstepR P sbR) s_81540 :=
  (segR (by decide) r_80643_80671).trans <| (segR (by decide) r_80671_80701).trans <| (segR (by decide) r_80701_80732).trans <| (segR (by decide) r_80732_80762).trans <| (segR (by decide) r_80762_80793).trans <| (segR (by decide) r_80793_80820).trans <| (segR (by decide) r_80820_80853).trans <| (segR (by decide) r_80853_80882).trans <| (segR (by decide) r_80882_80912).trans <| (segR (by decide) r_80912_80941).trans <| (segR (by decide) r_80941_80970).trans <| (segR (by decide) r_80970_80997).trans <| (segR (by decide) r_80997_81032).trans <| (segR (by decide) r_81032_81058).trans <| (segR (by decide) r_81058_81090).trans <| (segR (by decide) r_81090_81118).trans <| (segR (by decide) r_81118_81153).trans <| (segR (by decide) r_81153_81179).trans <| (segR (by decide) r_81179_81210).trans <| (segR (by decide) r_81210_81238).trans <| (segR (by decide) r_81238_81271).trans <| (segR (by decide) r_81271_81301).trans <| (segR (by decide) r_81301_81327).trans <| (segR (by decide) r_81327_81358).trans <| (segR (by decide) r_81358_81388).trans <| (segR (by decide) r_81388_81423).trans <| (segR (by decide) r_81423_81448).trans <| (segR (by decide) r_81448_81482).trans <| (segR (by decide) r_81482_81508).trans <| segR (by decide) r_81508_81540

end PackLean.D44.Cubindod.KC
