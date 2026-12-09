-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f04 of the far segments 04 (v1.0.0 KR/Far04.lean), from the parts KR/Far04_q*.lean.
import PackLean.D44.Icoinico.KR.Far04_q0
import PackLean.D44.Icoinico.KR.Far04_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 3798 から歩 4702 まで（区間 30 本をつないだもの）。 -/
theorem f04 : (toks.drop 3798).foldl (wstepR P sbR) s_3798 = (toks.drop 4702).foldl (wstepR P sbR) s_4702 :=
  (segR (by decide) r_3798_3831).trans <| (segR (by decide) r_3831_3861).trans <| (segR (by decide) r_3861_3891).trans <| (segR (by decide) r_3891_3919).trans <| (segR (by decide) r_3919_3950).trans <| (segR (by decide) r_3950_3981).trans <| (segR (by decide) r_3981_4010).trans <| (segR (by decide) r_4010_4040).trans <| (segR (by decide) r_4040_4069).trans <| (segR (by decide) r_4069_4099).trans <| (segR (by decide) r_4099_4131).trans <| (segR (by decide) r_4131_4160).trans <| (segR (by decide) r_4160_4188).trans <| (segR (by decide) r_4188_4219).trans <| (segR (by decide) r_4219_4249).trans <| (segR (by decide) r_4249_4280).trans <| (segR (by decide) r_4280_4310).trans <| (segR (by decide) r_4310_4340).trans <| (segR (by decide) r_4340_4370).trans <| (segR (by decide) r_4370_4400).trans <| (segR (by decide) r_4400_4429).trans <| (segR (by decide) r_4429_4458).trans <| (segR (by decide) r_4458_4490).trans <| (segR (by decide) r_4490_4520).trans <| (segR (by decide) r_4520_4551).trans <| (segR (by decide) r_4551_4579).trans <| (segR (by decide) r_4579_4613).trans <| (segR (by decide) r_4613_4642).trans <| (segR (by decide) r_4642_4673).trans <| segR (by decide) r_4673_4702

end PackLean.D44.Icoinico.KC
