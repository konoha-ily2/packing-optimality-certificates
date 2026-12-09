-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f59 of the far segments 59 (v1.0.0 KR/Far59.lean), from the parts KR/Far59_q*.lean.
import PackLean.D44.Dodindod.KR.Far59_q0
import PackLean.D44.Dodindod.KR.Far59_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 55713 から歩 56636 まで（区間 30 本をつないだもの）。 -/
theorem f59 : (toks.drop 55713).foldl (wstepR P sbR) s_55713 = (toks.drop 56636).foldl (wstepR P sbR) s_56636 :=
  (segR (by decide) r_55713_55744).trans <| (segR (by decide) r_55744_55775).trans <| (segR (by decide) r_55775_55804).trans <| (segR (by decide) r_55804_55833).trans <| (segR (by decide) r_55833_55868).trans <| (segR (by decide) r_55868_55897).trans <| (segR (by decide) r_55897_55927).trans <| (segR (by decide) r_55927_55956).trans <| (segR (by decide) r_55956_55987).trans <| (segR (by decide) r_55987_56015).trans <| (segR (by decide) r_56015_56046).trans <| (segR (by decide) r_56046_56077).trans <| (segR (by decide) r_56077_56106).trans <| (segR (by decide) r_56106_56136).trans <| (segR (by decide) r_56136_56166).trans <| (segR (by decide) r_56166_56197).trans <| (segR (by decide) r_56197_56226).trans <| (segR (by decide) r_56226_56257).trans <| (segR (by decide) r_56257_56285).trans <| (segR (by decide) r_56285_56317).trans <| (segR (by decide) r_56317_56344).trans <| (segR (by decide) r_56344_56376).trans <| (segR (by decide) r_56376_56405).trans <| (segR (by decide) r_56405_56437).trans <| (segR (by decide) r_56437_56468).trans <| (segR (by decide) r_56468_56501).trans <| (segR (by decide) r_56501_56535).trans <| (segR (by decide) r_56535_56564).trans <| (segR (by decide) r_56564_56600).trans <| segR (by decide) r_56600_56636

end PackLean.D44.Dodindod.KC
