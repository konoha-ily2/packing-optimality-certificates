-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f19 of the far segments 19 (v1.0.0 KR/Far19.lean), from the parts KR/Far19_q*.lean.
import PackLean.D44.Dodindod.KR.Far19_q0
import PackLean.D44.Dodindod.KR.Far19_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 18053 から歩 18997 まで（区間 30 本をつないだもの）。 -/
theorem f19 : (toks.drop 18053).foldl (wstepR P sbR) s_18053 = (toks.drop 18997).foldl (wstepR P sbR) s_18997 :=
  (segR (by decide) r_18053_18089).trans <| (segR (by decide) r_18089_18126).trans <| (segR (by decide) r_18126_18160).trans <| (segR (by decide) r_18160_18197).trans <| (segR (by decide) r_18197_18228).trans <| (segR (by decide) r_18228_18257).trans <| (segR (by decide) r_18257_18291).trans <| (segR (by decide) r_18291_18323).trans <| (segR (by decide) r_18323_18357).trans <| (segR (by decide) r_18357_18386).trans <| (segR (by decide) r_18386_18422).trans <| (segR (by decide) r_18422_18456).trans <| (segR (by decide) r_18456_18485).trans <| (segR (by decide) r_18485_18516).trans <| (segR (by decide) r_18516_18545).trans <| (segR (by decide) r_18545_18575).trans <| (segR (by decide) r_18575_18604).trans <| (segR (by decide) r_18604_18636).trans <| (segR (by decide) r_18636_18665).trans <| (segR (by decide) r_18665_18693).trans <| (segR (by decide) r_18693_18724).trans <| (segR (by decide) r_18724_18755).trans <| (segR (by decide) r_18755_18783).trans <| (segR (by decide) r_18783_18816).trans <| (segR (by decide) r_18816_18846).trans <| (segR (by decide) r_18846_18875).trans <| (segR (by decide) r_18875_18907).trans <| (segR (by decide) r_18907_18936).trans <| (segR (by decide) r_18936_18963).trans <| segR (by decide) r_18963_18997

end PackLean.D44.Dodindod.KC
