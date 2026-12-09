-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f30 of the far segments 30 (v1.0.0 KR/Far30.lean), from the parts KR/Far30_q*.lean.
import PackLean.D44.Dodindod.KR.Far30_q0
import PackLean.D44.Dodindod.KR.Far30_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 28263 から歩 29171 まで（区間 30 本をつないだもの）。 -/
theorem f30 : (toks.drop 28263).foldl (wstepR P sbR) s_28263 = (toks.drop 29171).foldl (wstepR P sbR) s_29171 :=
  (segR (by decide) r_28263_28295).trans <| (segR (by decide) r_28295_28325).trans <| (segR (by decide) r_28325_28357).trans <| (segR (by decide) r_28357_28384).trans <| (segR (by decide) r_28384_28417).trans <| (segR (by decide) r_28417_28444).trans <| (segR (by decide) r_28444_28476).trans <| (segR (by decide) r_28476_28505).trans <| (segR (by decide) r_28505_28536).trans <| (segR (by decide) r_28536_28567).trans <| (segR (by decide) r_28567_28594).trans <| (segR (by decide) r_28594_28627).trans <| (segR (by decide) r_28627_28659).trans <| (segR (by decide) r_28659_28686).trans <| (segR (by decide) r_28686_28715).trans <| (segR (by decide) r_28715_28747).trans <| (segR (by decide) r_28747_28775).trans <| (segR (by decide) r_28775_28803).trans <| (segR (by decide) r_28803_28835).trans <| (segR (by decide) r_28835_28863).trans <| (segR (by decide) r_28863_28893).trans <| (segR (by decide) r_28893_28925).trans <| (segR (by decide) r_28925_28956).trans <| (segR (by decide) r_28956_28986).trans <| (segR (by decide) r_28986_29019).trans <| (segR (by decide) r_29019_29049).trans <| (segR (by decide) r_29049_29078).trans <| (segR (by decide) r_29078_29111).trans <| (segR (by decide) r_29111_29141).trans <| segR (by decide) r_29141_29171

end PackLean.D44.Dodindod.KC
