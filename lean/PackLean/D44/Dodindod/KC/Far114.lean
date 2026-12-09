-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f114 of the far segments 114 (v1.0.0 KR/Far114.lean), from the parts KR/Far114_q*.lean.
import PackLean.D44.Dodindod.KR.Far114_q0
import PackLean.D44.Dodindod.KR.Far114_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 106330 から歩 107227 まで（区間 30 本をつないだもの）。 -/
theorem f114 : (toks.drop 106330).foldl (wstepR P sbR) s_106330 = (toks.drop 107227).foldl (wstepR P sbR) s_107227 :=
  (segR (by decide) r_106330_106365).trans <| (segR (by decide) r_106365_106392).trans <| (segR (by decide) r_106392_106423).trans <| (segR (by decide) r_106423_106449).trans <| (segR (by decide) r_106449_106482).trans <| (segR (by decide) r_106482_106509).trans <| (segR (by decide) r_106509_106540).trans <| (segR (by decide) r_106540_106570).trans <| (segR (by decide) r_106570_106600).trans <| (segR (by decide) r_106600_106629).trans <| (segR (by decide) r_106629_106657).trans <| (segR (by decide) r_106657_106696).trans <| (segR (by decide) r_106696_106726).trans <| (segR (by decide) r_106726_106755).trans <| (segR (by decide) r_106755_106785).trans <| (segR (by decide) r_106785_106812).trans <| (segR (by decide) r_106812_106840).trans <| (segR (by decide) r_106840_106870).trans <| (segR (by decide) r_106870_106903).trans <| (segR (by decide) r_106903_106929).trans <| (segR (by decide) r_106929_106960).trans <| (segR (by decide) r_106960_106987).trans <| (segR (by decide) r_106987_107020).trans <| (segR (by decide) r_107020_107047).trans <| (segR (by decide) r_107047_107077).trans <| (segR (by decide) r_107077_107108).trans <| (segR (by decide) r_107108_107139).trans <| (segR (by decide) r_107139_107168).trans <| (segR (by decide) r_107168_107197).trans <| segR (by decide) r_107197_107227

end PackLean.D44.Dodindod.KC
