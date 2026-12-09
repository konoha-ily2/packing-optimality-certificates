-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f14 of the far segments 14 (v1.0.0 KR/Far14.lean), from the parts KR/Far14_q*.lean.
import PackLean.D44.Icoinico.KR.Far14_q0
import PackLean.D44.Icoinico.KR.Far14_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 12804 から歩 13703 まで（区間 30 本をつないだもの）。 -/
theorem f14 : (toks.drop 12804).foldl (wstepR P sbR) s_12804 = (toks.drop 13703).foldl (wstepR P sbR) s_13703 :=
  (segR (by decide) r_12804_12836).trans <| (segR (by decide) r_12836_12864).trans <| (segR (by decide) r_12864_12893).trans <| (segR (by decide) r_12893_12925).trans <| (segR (by decide) r_12925_12953).trans <| (segR (by decide) r_12953_12989).trans <| (segR (by decide) r_12989_13017).trans <| (segR (by decide) r_13017_13046).trans <| (segR (by decide) r_13046_13074).trans <| (segR (by decide) r_13074_13103).trans <| (segR (by decide) r_13103_13137).trans <| (segR (by decide) r_13137_13164).trans <| (segR (by decide) r_13164_13193).trans <| (segR (by decide) r_13193_13225).trans <| (segR (by decide) r_13225_13253).trans <| (segR (by decide) r_13253_13286).trans <| (segR (by decide) r_13286_13312).trans <| (segR (by decide) r_13312_13346).trans <| (segR (by decide) r_13346_13371).trans <| (segR (by decide) r_13371_13402).trans <| (segR (by decide) r_13402_13434).trans <| (segR (by decide) r_13434_13466).trans <| (segR (by decide) r_13466_13494).trans <| (segR (by decide) r_13494_13526).trans <| (segR (by decide) r_13526_13554).trans <| (segR (by decide) r_13554_13585).trans <| (segR (by decide) r_13585_13614).trans <| (segR (by decide) r_13614_13646).trans <| (segR (by decide) r_13646_13675).trans <| segR (by decide) r_13675_13703

end PackLean.D44.Icoinico.KC
