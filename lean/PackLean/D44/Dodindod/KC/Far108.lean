-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f108 of the far segments 108 (v1.0.0 KR/Far108.lean), from the parts KR/Far108_q*.lean.
import PackLean.D44.Dodindod.KR.Far108_q0
import PackLean.D44.Dodindod.KR.Far108_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 100934 から歩 101834 まで（区間 30 本をつないだもの）。 -/
theorem f108 : (toks.drop 100934).foldl (wstepR P sbR) s_100934 = (toks.drop 101834).foldl (wstepR P sbR) s_101834 :=
  (segR (by decide) r_100934_100961).trans <| (segR (by decide) r_100961_100994).trans <| (segR (by decide) r_100994_101021).trans <| (segR (by decide) r_101021_101053).trans <| (segR (by decide) r_101053_101084).trans <| (segR (by decide) r_101084_101112).trans <| (segR (by decide) r_101112_101140).trans <| (segR (by decide) r_101140_101177).trans <| (segR (by decide) r_101177_101207).trans <| (segR (by decide) r_101207_101237).trans <| (segR (by decide) r_101237_101268).trans <| (segR (by decide) r_101268_101298).trans <| (segR (by decide) r_101298_101327).trans <| (segR (by decide) r_101327_101357).trans <| (segR (by decide) r_101357_101384).trans <| (segR (by decide) r_101384_101416).trans <| (segR (by decide) r_101416_101448).trans <| (segR (by decide) r_101448_101478).trans <| (segR (by decide) r_101478_101509).trans <| (segR (by decide) r_101509_101538).trans <| (segR (by decide) r_101538_101569).trans <| (segR (by decide) r_101569_101597).trans <| (segR (by decide) r_101597_101625).trans <| (segR (by decide) r_101625_101655).trans <| (segR (by decide) r_101655_101688).trans <| (segR (by decide) r_101688_101717).trans <| (segR (by decide) r_101717_101746).trans <| (segR (by decide) r_101746_101777).trans <| (segR (by decide) r_101777_101806).trans <| segR (by decide) r_101806_101834

end PackLean.D44.Dodindod.KC
