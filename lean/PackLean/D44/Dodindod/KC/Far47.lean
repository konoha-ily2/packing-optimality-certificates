-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f47 of the far segments 47 (v1.0.0 KR/Far47.lean), from the parts KR/Far47_q*.lean.
import PackLean.D44.Dodindod.KR.Far47_q0
import PackLean.D44.Dodindod.KR.Far47_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 44510 から歩 45408 まで（区間 30 本をつないだもの）。 -/
theorem f47 : (toks.drop 44510).foldl (wstepR P sbR) s_44510 = (toks.drop 45408).foldl (wstepR P sbR) s_45408 :=
  (segR (by decide) r_44510_44542).trans <| (segR (by decide) r_44542_44569).trans <| (segR (by decide) r_44569_44600).trans <| (segR (by decide) r_44600_44628).trans <| (segR (by decide) r_44628_44661).trans <| (segR (by decide) r_44661_44690).trans <| (segR (by decide) r_44690_44719).trans <| (segR (by decide) r_44719_44750).trans <| (segR (by decide) r_44750_44781).trans <| (segR (by decide) r_44781_44808).trans <| (segR (by decide) r_44808_44840).trans <| (segR (by decide) r_44840_44869).trans <| (segR (by decide) r_44869_44898).trans <| (segR (by decide) r_44898_44932).trans <| (segR (by decide) r_44932_44963).trans <| (segR (by decide) r_44963_44992).trans <| (segR (by decide) r_44992_45019).trans <| (segR (by decide) r_45019_45049).trans <| (segR (by decide) r_45049_45081).trans <| (segR (by decide) r_45081_45108).trans <| (segR (by decide) r_45108_45138).trans <| (segR (by decide) r_45138_45169).trans <| (segR (by decide) r_45169_45197).trans <| (segR (by decide) r_45197_45226).trans <| (segR (by decide) r_45226_45255).trans <| (segR (by decide) r_45255_45290).trans <| (segR (by decide) r_45290_45317).trans <| (segR (by decide) r_45317_45349).trans <| (segR (by decide) r_45349_45375).trans <| segR (by decide) r_45375_45408

end PackLean.D44.Dodindod.KC
