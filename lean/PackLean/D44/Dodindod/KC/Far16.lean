-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f16 of the far segments 16 (v1.0.0 KR/Far16.lean), from the parts KR/Far16_q*.lean.
import PackLean.D44.Dodindod.KR.Far16_q0
import PackLean.D44.Dodindod.KR.Far16_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 15202 から歩 16167 まで（区間 30 本をつないだもの）。 -/
theorem f16 : (toks.drop 15202).foldl (wstepR P sbR) s_15202 = (toks.drop 16167).foldl (wstepR P sbR) s_16167 :=
  (segR (by decide) r_15202_15234).trans <| (segR (by decide) r_15234_15264).trans <| (segR (by decide) r_15264_15293).trans <| (segR (by decide) r_15293_15324).trans <| (segR (by decide) r_15324_15352).trans <| (segR (by decide) r_15352_15398).trans <| (segR (by decide) r_15398_15431).trans <| (segR (by decide) r_15431_15460).trans <| (segR (by decide) r_15460_15493).trans <| (segR (by decide) r_15493_15526).trans <| (segR (by decide) r_15526_15555).trans <| (segR (by decide) r_15555_15595).trans <| (segR (by decide) r_15595_15629).trans <| (segR (by decide) r_15629_15674).trans <| (segR (by decide) r_15674_15709).trans <| (segR (by decide) r_15709_15739).trans <| (segR (by decide) r_15739_15774).trans <| (segR (by decide) r_15774_15802).trans <| (segR (by decide) r_15802_15832).trans <| (segR (by decide) r_15832_15861).trans <| (segR (by decide) r_15861_15897).trans <| (segR (by decide) r_15897_15928).trans <| (segR (by decide) r_15928_15957).trans <| (segR (by decide) r_15957_15987).trans <| (segR (by decide) r_15987_16017).trans <| (segR (by decide) r_16017_16048).trans <| (segR (by decide) r_16048_16077).trans <| (segR (by decide) r_16077_16106).trans <| (segR (by decide) r_16106_16137).trans <| segR (by decide) r_16137_16167

end PackLean.D44.Dodindod.KC
