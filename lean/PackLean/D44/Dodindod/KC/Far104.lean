-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f104 of the far segments 104 (v1.0.0 KR/Far104.lean), from the parts KR/Far104_q*.lean.
import PackLean.D44.Dodindod.KR.Far104_q0
import PackLean.D44.Dodindod.KR.Far104_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 97335 から歩 98238 まで（区間 30 本をつないだもの）。 -/
theorem f104 : (toks.drop 97335).foldl (wstepR P sbR) s_97335 = (toks.drop 98238).foldl (wstepR P sbR) s_98238 :=
  (segR (by decide) r_97335_97365).trans <| (segR (by decide) r_97365_97395).trans <| (segR (by decide) r_97395_97424).trans <| (segR (by decide) r_97424_97455).trans <| (segR (by decide) r_97455_97484).trans <| (segR (by decide) r_97484_97515).trans <| (segR (by decide) r_97515_97545).trans <| (segR (by decide) r_97545_97575).trans <| (segR (by decide) r_97575_97604).trans <| (segR (by decide) r_97604_97636).trans <| (segR (by decide) r_97636_97668).trans <| (segR (by decide) r_97668_97697).trans <| (segR (by decide) r_97697_97727).trans <| (segR (by decide) r_97727_97757).trans <| (segR (by decide) r_97757_97786).trans <| (segR (by decide) r_97786_97815).trans <| (segR (by decide) r_97815_97844).trans <| (segR (by decide) r_97844_97874).trans <| (segR (by decide) r_97874_97903).trans <| (segR (by decide) r_97903_97935).trans <| (segR (by decide) r_97935_97966).trans <| (segR (by decide) r_97966_97995).trans <| (segR (by decide) r_97995_98024).trans <| (segR (by decide) r_98024_98057).trans <| (segR (by decide) r_98057_98087).trans <| (segR (by decide) r_98087_98117).trans <| (segR (by decide) r_98117_98147).trans <| (segR (by decide) r_98147_98176).trans <| (segR (by decide) r_98176_98208).trans <| segR (by decide) r_98208_98238

end PackLean.D44.Dodindod.KC
