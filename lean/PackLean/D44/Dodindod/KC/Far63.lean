-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f63 of the far segments 63 (v1.0.0 KR/Far63.lean), from the parts KR/Far63_q*.lean.
import PackLean.D44.Dodindod.KR.Far63_q0
import PackLean.D44.Dodindod.KR.Far63_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 59431 から歩 60328 まで（区間 30 本をつないだもの）。 -/
theorem f63 : (toks.drop 59431).foldl (wstepR P sbR) s_59431 = (toks.drop 60328).foldl (wstepR P sbR) s_60328 :=
  (segR (by decide) r_59431_59457).trans <| (segR (by decide) r_59457_59488).trans <| (segR (by decide) r_59488_59521).trans <| (segR (by decide) r_59521_59550).trans <| (segR (by decide) r_59550_59576).trans <| (segR (by decide) r_59576_59607).trans <| (segR (by decide) r_59607_59640).trans <| (segR (by decide) r_59640_59668).trans <| (segR (by decide) r_59668_59696).trans <| (segR (by decide) r_59696_59730).trans <| (segR (by decide) r_59730_59759).trans <| (segR (by decide) r_59759_59788).trans <| (segR (by decide) r_59788_59820).trans <| (segR (by decide) r_59820_59849).trans <| (segR (by decide) r_59849_59880).trans <| (segR (by decide) r_59880_59908).trans <| (segR (by decide) r_59908_59938).trans <| (segR (by decide) r_59938_59970).trans <| (segR (by decide) r_59970_60000).trans <| (segR (by decide) r_60000_60028).trans <| (segR (by decide) r_60028_60059).trans <| (segR (by decide) r_60059_60090).trans <| (segR (by decide) r_60090_60121).trans <| (segR (by decide) r_60121_60149).trans <| (segR (by decide) r_60149_60180).trans <| (segR (by decide) r_60180_60207).trans <| (segR (by decide) r_60207_60239).trans <| (segR (by decide) r_60239_60270).trans <| (segR (by decide) r_60270_60301).trans <| segR (by decide) r_60301_60328

end PackLean.D44.Dodindod.KC
