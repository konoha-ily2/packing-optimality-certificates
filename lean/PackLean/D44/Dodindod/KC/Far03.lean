-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f03 of the far segments 03 (v1.0.0 KR/Far03.lean), from the parts KR/Far03_q*.lean.
import PackLean.D44.Dodindod.KR.Far03_q0
import PackLean.D44.Dodindod.KR.Far03_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 3027 から歩 3991 まで（区間 30 本をつないだもの）。 -/
theorem f03 : (toks.drop 3027).foldl (wstepR P sbR) s_3027 = (toks.drop 3991).foldl (wstepR P sbR) s_3991 :=
  (segR (by decide) r_3027_3059).trans <| (segR (by decide) r_3059_3088).trans <| (segR (by decide) r_3088_3118).trans <| (segR (by decide) r_3118_3145).trans <| (segR (by decide) r_3145_3180).trans <| (segR (by decide) r_3180_3215).trans <| (segR (by decide) r_3215_3246).trans <| (segR (by decide) r_3246_3281).trans <| (segR (by decide) r_3281_3317).trans <| (segR (by decide) r_3317_3356).trans <| (segR (by decide) r_3356_3386).trans <| (segR (by decide) r_3386_3418).trans <| (segR (by decide) r_3418_3447).trans <| (segR (by decide) r_3447_3483).trans <| (segR (by decide) r_3483_3518).trans <| (segR (by decide) r_3518_3550).trans <| (segR (by decide) r_3550_3579).trans <| (segR (by decide) r_3579_3607).trans <| (segR (by decide) r_3607_3637).trans <| (segR (by decide) r_3637_3669).trans <| (segR (by decide) r_3669_3700).trans <| (segR (by decide) r_3700_3727).trans <| (segR (by decide) r_3727_3760).trans <| (segR (by decide) r_3760_3789).trans <| (segR (by decide) r_3789_3818).trans <| (segR (by decide) r_3818_3844).trans <| (segR (by decide) r_3844_3887).trans <| (segR (by decide) r_3887_3919).trans <| (segR (by decide) r_3919_3954).trans <| segR (by decide) r_3954_3991

end PackLean.D44.Dodindod.KC
