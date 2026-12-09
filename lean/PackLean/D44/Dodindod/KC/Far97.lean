-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f97 of the far segments 97 (v1.0.0 KR/Far97.lean), from the parts KR/Far97_q*.lean.
import PackLean.D44.Dodindod.KR.Far97_q0
import PackLean.D44.Dodindod.KR.Far97_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 90760 から歩 91770 まで（区間 30 本をつないだもの）。 -/
theorem f97 : (toks.drop 90760).foldl (wstepR P sbR) s_90760 = (toks.drop 91770).foldl (wstepR P sbR) s_91770 :=
  (segR (by decide) r_90760_90789).trans <| (segR (by decide) r_90789_90826).trans <| (segR (by decide) r_90826_90858).trans <| (segR (by decide) r_90858_90893).trans <| (segR (by decide) r_90893_90922).trans <| (segR (by decide) r_90922_90951).trans <| (segR (by decide) r_90951_90987).trans <| (segR (by decide) r_90987_91016).trans <| (segR (by decide) r_91016_91047).trans <| (segR (by decide) r_91047_91078).trans <| (segR (by decide) r_91078_91130).trans <| (segR (by decide) r_91130_91164).trans <| (segR (by decide) r_91164_91194).trans <| (segR (by decide) r_91194_91227).trans <| (segR (by decide) r_91227_91263).trans <| (segR (by decide) r_91263_91307).trans <| (segR (by decide) r_91307_91339).trans <| (segR (by decide) r_91339_91376).trans <| (segR (by decide) r_91376_91406).trans <| (segR (by decide) r_91406_91434).trans <| (segR (by decide) r_91434_91461).trans <| (segR (by decide) r_91461_91492).trans <| (segR (by decide) r_91492_91522).trans <| (segR (by decide) r_91522_91549).trans <| (segR (by decide) r_91549_91579).trans <| (segR (by decide) r_91579_91629).trans <| (segR (by decide) r_91629_91663).trans <| (segR (by decide) r_91663_91693).trans <| (segR (by decide) r_91693_91726).trans <| segR (by decide) r_91726_91770

end PackLean.D44.Dodindod.KC
