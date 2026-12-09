-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f92 of the far segments 92 (v1.0.0 KR/Far92.lean), from the parts KR/Far92_q*.lean.
import PackLean.D44.Dodindod.KR.Far92_q0
import PackLean.D44.Dodindod.KR.Far92_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 85958 から歩 86902 まで（区間 30 本をつないだもの）。 -/
theorem f92 : (toks.drop 85958).foldl (wstepR P sbR) s_85958 = (toks.drop 86902).foldl (wstepR P sbR) s_86902 :=
  (segR (by decide) r_85958_85987).trans <| (segR (by decide) r_85987_86016).trans <| (segR (by decide) r_86016_86051).trans <| (segR (by decide) r_86051_86081).trans <| (segR (by decide) r_86081_86110).trans <| (segR (by decide) r_86110_86141).trans <| (segR (by decide) r_86141_86169).trans <| (segR (by decide) r_86169_86201).trans <| (segR (by decide) r_86201_86232).trans <| (segR (by decide) r_86232_86264).trans <| (segR (by decide) r_86264_86296).trans <| (segR (by decide) r_86296_86322).trans <| (segR (by decide) r_86322_86353).trans <| (segR (by decide) r_86353_86381).trans <| (segR (by decide) r_86381_86413).trans <| (segR (by decide) r_86413_86441).trans <| (segR (by decide) r_86441_86472).trans <| (segR (by decide) r_86472_86505).trans <| (segR (by decide) r_86505_86542).trans <| (segR (by decide) r_86542_86576).trans <| (segR (by decide) r_86576_86606).trans <| (segR (by decide) r_86606_86637).trans <| (segR (by decide) r_86637_86669).trans <| (segR (by decide) r_86669_86700).trans <| (segR (by decide) r_86700_86736).trans <| (segR (by decide) r_86736_86769).trans <| (segR (by decide) r_86769_86804).trans <| (segR (by decide) r_86804_86842).trans <| (segR (by decide) r_86842_86870).trans <| segR (by decide) r_86870_86902

end PackLean.D44.Dodindod.KC
