-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f43 of the far segments 43 (v1.0.0 KR/Far43.lean), from the parts KR/Far43_q*.lean.
import PackLean.D44.Dodindod.KR.Far43_q0
import PackLean.D44.Dodindod.KR.Far43_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 40906 から歩 41807 まで（区間 30 本をつないだもの）。 -/
theorem f43 : (toks.drop 40906).foldl (wstepR P sbR) s_40906 = (toks.drop 41807).foldl (wstepR P sbR) s_41807 :=
  (segR (by decide) r_40906_40935).trans <| (segR (by decide) r_40935_40967).trans <| (segR (by decide) r_40967_40996).trans <| (segR (by decide) r_40996_41027).trans <| (segR (by decide) r_41027_41057).trans <| (segR (by decide) r_41057_41084).trans <| (segR (by decide) r_41084_41118).trans <| (segR (by decide) r_41118_41145).trans <| (segR (by decide) r_41145_41176).trans <| (segR (by decide) r_41176_41207).trans <| (segR (by decide) r_41207_41235).trans <| (segR (by decide) r_41235_41266).trans <| (segR (by decide) r_41266_41294).trans <| (segR (by decide) r_41294_41326).trans <| (segR (by decide) r_41326_41354).trans <| (segR (by decide) r_41354_41385).trans <| (segR (by decide) r_41385_41417).trans <| (segR (by decide) r_41417_41448).trans <| (segR (by decide) r_41448_41477).trans <| (segR (by decide) r_41477_41506).trans <| (segR (by decide) r_41506_41536).trans <| (segR (by decide) r_41536_41568).trans <| (segR (by decide) r_41568_41596).trans <| (segR (by decide) r_41596_41628).trans <| (segR (by decide) r_41628_41659).trans <| (segR (by decide) r_41659_41687).trans <| (segR (by decide) r_41687_41718).trans <| (segR (by decide) r_41718_41749).trans <| (segR (by decide) r_41749_41776).trans <| segR (by decide) r_41776_41807

end PackLean.D44.Dodindod.KC
