-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f55 of the far segments 55 (v1.0.0 KR/Far55.lean), from the parts KR/Far55_q*.lean.
import PackLean.D44.Dodindod.KR.Far55_q0
import PackLean.D44.Dodindod.KR.Far55_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 52063 から歩 53005 まで（区間 30 本をつないだもの）。 -/
theorem f55 : (toks.drop 52063).foldl (wstepR P sbR) s_52063 = (toks.drop 53005).foldl (wstepR P sbR) s_53005 :=
  (segR (by decide) r_52063_52093).trans <| (segR (by decide) r_52093_52123).trans <| (segR (by decide) r_52123_52154).trans <| (segR (by decide) r_52154_52182).trans <| (segR (by decide) r_52182_52215).trans <| (segR (by decide) r_52215_52246).trans <| (segR (by decide) r_52246_52275).trans <| (segR (by decide) r_52275_52303).trans <| (segR (by decide) r_52303_52337).trans <| (segR (by decide) r_52337_52379).trans <| (segR (by decide) r_52379_52408).trans <| (segR (by decide) r_52408_52440).trans <| (segR (by decide) r_52440_52468).trans <| (segR (by decide) r_52468_52499).trans <| (segR (by decide) r_52499_52528).trans <| (segR (by decide) r_52528_52559).trans <| (segR (by decide) r_52559_52589).trans <| (segR (by decide) r_52589_52617).trans <| (segR (by decide) r_52617_52652).trans <| (segR (by decide) r_52652_52684).trans <| (segR (by decide) r_52684_52722).trans <| (segR (by decide) r_52722_52764).trans <| (segR (by decide) r_52764_52792).trans <| (segR (by decide) r_52792_52822).trans <| (segR (by decide) r_52822_52852).trans <| (segR (by decide) r_52852_52881).trans <| (segR (by decide) r_52881_52915).trans <| (segR (by decide) r_52915_52943).trans <| (segR (by decide) r_52943_52978).trans <| segR (by decide) r_52978_53005

end PackLean.D44.Dodindod.KC
