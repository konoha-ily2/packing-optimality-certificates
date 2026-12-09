-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f55 of the far segments 55 (v1.0.0 KR/Far55.lean), from the parts KR/Far55_q*.lean.
import PackLean.D44.Cubindod.KR.Far55_q0
import PackLean.D44.Cubindod.KR.Far55_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 50049 から歩 50953 まで（区間 30 本をつないだもの）。 -/
theorem f55 : (toks.drop 50049).foldl (wstepR P sbR) s_50049 = (toks.drop 50953).foldl (wstepR P sbR) s_50953 :=
  (segR (by decide) r_50049_50082).trans <| (segR (by decide) r_50082_50111).trans <| (segR (by decide) r_50111_50139).trans <| (segR (by decide) r_50139_50171).trans <| (segR (by decide) r_50171_50198).trans <| (segR (by decide) r_50198_50226).trans <| (segR (by decide) r_50226_50257).trans <| (segR (by decide) r_50257_50287).trans <| (segR (by decide) r_50287_50320).trans <| (segR (by decide) r_50320_50349).trans <| (segR (by decide) r_50349_50381).trans <| (segR (by decide) r_50381_50410).trans <| (segR (by decide) r_50410_50440).trans <| (segR (by decide) r_50440_50468).trans <| (segR (by decide) r_50468_50498).trans <| (segR (by decide) r_50498_50527).trans <| (segR (by decide) r_50527_50560).trans <| (segR (by decide) r_50560_50592).trans <| (segR (by decide) r_50592_50622).trans <| (segR (by decide) r_50622_50650).trans <| (segR (by decide) r_50650_50683).trans <| (segR (by decide) r_50683_50713).trans <| (segR (by decide) r_50713_50741).trans <| (segR (by decide) r_50741_50772).trans <| (segR (by decide) r_50772_50802).trans <| (segR (by decide) r_50802_50832).trans <| (segR (by decide) r_50832_50860).trans <| (segR (by decide) r_50860_50891).trans <| (segR (by decide) r_50891_50923).trans <| segR (by decide) r_50923_50953

end PackLean.D44.Cubindod.KC
