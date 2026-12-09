-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f111 of the far segments 111 (v1.0.0 KR/Far111.lean), from the parts KR/Far111_q*.lean.
import PackLean.D44.Dodindod.KR.Far111_q0
import PackLean.D44.Dodindod.KR.Far111_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 103631 から歩 104533 まで（区間 30 本をつないだもの）。 -/
theorem f111 : (toks.drop 103631).foldl (wstepR P sbR) s_103631 = (toks.drop 104533).foldl (wstepR P sbR) s_104533 :=
  (segR (by decide) r_103631_103659).trans <| (segR (by decide) r_103659_103688).trans <| (segR (by decide) r_103688_103719).trans <| (segR (by decide) r_103719_103748).trans <| (segR (by decide) r_103748_103777).trans <| (segR (by decide) r_103777_103808).trans <| (segR (by decide) r_103808_103837).trans <| (segR (by decide) r_103837_103866).trans <| (segR (by decide) r_103866_103903).trans <| (segR (by decide) r_103903_103934).trans <| (segR (by decide) r_103934_103963).trans <| (segR (by decide) r_103963_103992).trans <| (segR (by decide) r_103992_104024).trans <| (segR (by decide) r_104024_104054).trans <| (segR (by decide) r_104054_104084).trans <| (segR (by decide) r_104084_104116).trans <| (segR (by decide) r_104116_104143).trans <| (segR (by decide) r_104143_104173).trans <| (segR (by decide) r_104173_104204).trans <| (segR (by decide) r_104204_104234).trans <| (segR (by decide) r_104234_104262).trans <| (segR (by decide) r_104262_104296).trans <| (segR (by decide) r_104296_104322).trans <| (segR (by decide) r_104322_104351).trans <| (segR (by decide) r_104351_104382).trans <| (segR (by decide) r_104382_104414).trans <| (segR (by decide) r_104414_104444).trans <| (segR (by decide) r_104444_104474).trans <| (segR (by decide) r_104474_104505).trans <| segR (by decide) r_104505_104533

end PackLean.D44.Dodindod.KC
