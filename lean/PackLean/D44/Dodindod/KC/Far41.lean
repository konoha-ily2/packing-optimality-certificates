-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f41 of the far segments 41 (v1.0.0 KR/Far41.lean), from the parts KR/Far41_q*.lean.
import PackLean.D44.Dodindod.KR.Far41_q0
import PackLean.D44.Dodindod.KR.Far41_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 39105 から歩 40007 まで（区間 30 本をつないだもの）。 -/
theorem f41 : (toks.drop 39105).foldl (wstepR P sbR) s_39105 = (toks.drop 40007).foldl (wstepR P sbR) s_40007 :=
  (segR (by decide) r_39105_39137).trans <| (segR (by decide) r_39137_39167).trans <| (segR (by decide) r_39167_39198).trans <| (segR (by decide) r_39198_39227).trans <| (segR (by decide) r_39227_39257).trans <| (segR (by decide) r_39257_39287).trans <| (segR (by decide) r_39287_39319).trans <| (segR (by decide) r_39319_39347).trans <| (segR (by decide) r_39347_39377).trans <| (segR (by decide) r_39377_39409).trans <| (segR (by decide) r_39409_39438).trans <| (segR (by decide) r_39438_39468).trans <| (segR (by decide) r_39468_39496).trans <| (segR (by decide) r_39496_39529).trans <| (segR (by decide) r_39529_39556).trans <| (segR (by decide) r_39556_39586).trans <| (segR (by decide) r_39586_39617).trans <| (segR (by decide) r_39617_39645).trans <| (segR (by decide) r_39645_39678).trans <| (segR (by decide) r_39678_39708).trans <| (segR (by decide) r_39708_39738).trans <| (segR (by decide) r_39738_39767).trans <| (segR (by decide) r_39767_39796).trans <| (segR (by decide) r_39796_39825).trans <| (segR (by decide) r_39825_39856).trans <| (segR (by decide) r_39856_39887).trans <| (segR (by decide) r_39887_39915).trans <| (segR (by decide) r_39915_39945).trans <| (segR (by decide) r_39945_39975).trans <| segR (by decide) r_39975_40007

end PackLean.D44.Dodindod.KC
