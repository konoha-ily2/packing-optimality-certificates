-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f27 of the far segments 27 (v1.0.0 KR/Far27.lean), from the parts KR/Far27_q*.lean.
import PackLean.D44.Octinoct.KR.Far27_q0
import PackLean.D44.Octinoct.KR.Far27_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 24866 から歩 25953 まで（区間 30 本をつないだもの）。 -/
theorem f27 : (toks.drop 24866).foldl (wstepR P sbR) s_24866 = (toks.drop 25953).foldl (wstepR P sbR) s_25953 :=
  (segR (by decide) r_24866_24897).trans <| (segR (by decide) r_24897_24936).trans <| (segR (by decide) r_24936_24999).trans <| (segR (by decide) r_24999_25032).trans <| (segR (by decide) r_25032_25062).trans <| (segR (by decide) r_25062_25094).trans <| (segR (by decide) r_25094_25123).trans <| (segR (by decide) r_25123_25153).trans <| (segR (by decide) r_25153_25183).trans <| (segR (by decide) r_25183_25215).trans <| (segR (by decide) r_25215_25244).trans <| (segR (by decide) r_25244_25273).trans <| (segR (by decide) r_25273_25307).trans <| (segR (by decide) r_25307_25333).trans <| (segR (by decide) r_25333_25376).trans <| (segR (by decide) r_25376_25410).trans <| (segR (by decide) r_25410_25447).trans <| (segR (by decide) r_25447_25475).trans <| (segR (by decide) r_25475_25506).trans <| (segR (by decide) r_25506_25538).trans <| (segR (by decide) r_25538_25577).trans <| (segR (by decide) r_25577_25626).trans <| (segR (by decide) r_25626_25666).trans <| (segR (by decide) r_25666_25727).trans <| (segR (by decide) r_25727_25781).trans <| (segR (by decide) r_25781_25824).trans <| (segR (by decide) r_25824_25863).trans <| (segR (by decide) r_25863_25892).trans <| (segR (by decide) r_25892_25925).trans <| segR (by decide) r_25925_25953

end PackLean.D44.Octinoct.KC
