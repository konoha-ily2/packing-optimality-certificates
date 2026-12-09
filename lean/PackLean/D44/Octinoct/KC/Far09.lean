-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f09 of the far segments 09 (v1.0.0 KR/Far09.lean), from the parts KR/Far09_q*.lean.
import PackLean.D44.Octinoct.KR.Far09_q0
import PackLean.D44.Octinoct.KR.Far09_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 8416 から歩 9314 まで（区間 30 本をつないだもの）。 -/
theorem f09 : (toks.drop 8416).foldl (wstepR P sbR) s_8416 = (toks.drop 9314).foldl (wstepR P sbR) s_9314 :=
  (segR (by decide) r_8416_8446).trans <| (segR (by decide) r_8446_8475).trans <| (segR (by decide) r_8475_8505).trans <| (segR (by decide) r_8505_8535).trans <| (segR (by decide) r_8535_8565).trans <| (segR (by decide) r_8565_8597).trans <| (segR (by decide) r_8597_8625).trans <| (segR (by decide) r_8625_8655).trans <| (segR (by decide) r_8655_8687).trans <| (segR (by decide) r_8687_8715).trans <| (segR (by decide) r_8715_8745).trans <| (segR (by decide) r_8745_8775).trans <| (segR (by decide) r_8775_8806).trans <| (segR (by decide) r_8806_8833).trans <| (segR (by decide) r_8833_8865).trans <| (segR (by decide) r_8865_8895).trans <| (segR (by decide) r_8895_8925).trans <| (segR (by decide) r_8925_8956).trans <| (segR (by decide) r_8956_8984).trans <| (segR (by decide) r_8984_9019).trans <| (segR (by decide) r_9019_9043).trans <| (segR (by decide) r_9043_9077).trans <| (segR (by decide) r_9077_9105).trans <| (segR (by decide) r_9105_9137).trans <| (segR (by decide) r_9137_9166).trans <| (segR (by decide) r_9166_9197).trans <| (segR (by decide) r_9197_9227).trans <| (segR (by decide) r_9227_9256).trans <| (segR (by decide) r_9256_9287).trans <| segR (by decide) r_9287_9314

end PackLean.D44.Octinoct.KC
