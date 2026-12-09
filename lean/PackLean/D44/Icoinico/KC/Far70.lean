-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f70 of the far segments 70 (v1.0.0 KR/Far70.lean), from the parts KR/Far70_q*.lean.
import PackLean.D44.Icoinico.KR.Far70_q0
import PackLean.D44.Icoinico.KR.Far70_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 63922 から歩 64822 まで（区間 30 本をつないだもの）。 -/
theorem f70 : (toks.drop 63922).foldl (wstepR P sbR) s_63922 = (toks.drop 64822).foldl (wstepR P sbR) s_64822 :=
  (segR (by decide) r_63922_63952).trans <| (segR (by decide) r_63952_63982).trans <| (segR (by decide) r_63982_64015).trans <| (segR (by decide) r_64015_64045).trans <| (segR (by decide) r_64045_64072).trans <| (segR (by decide) r_64072_64103).trans <| (segR (by decide) r_64103_64134).trans <| (segR (by decide) r_64134_64162).trans <| (segR (by decide) r_64162_64192).trans <| (segR (by decide) r_64192_64224).trans <| (segR (by decide) r_64224_64253).trans <| (segR (by decide) r_64253_64284).trans <| (segR (by decide) r_64284_64311).trans <| (segR (by decide) r_64311_64343).trans <| (segR (by decide) r_64343_64375).trans <| (segR (by decide) r_64375_64400).trans <| (segR (by decide) r_64400_64430).trans <| (segR (by decide) r_64430_64460).trans <| (segR (by decide) r_64460_64495).trans <| (segR (by decide) r_64495_64526).trans <| (segR (by decide) r_64526_64554).trans <| (segR (by decide) r_64554_64585).trans <| (segR (by decide) r_64585_64613).trans <| (segR (by decide) r_64613_64641).trans <| (segR (by decide) r_64641_64674).trans <| (segR (by decide) r_64674_64705).trans <| (segR (by decide) r_64705_64733).trans <| (segR (by decide) r_64733_64766).trans <| (segR (by decide) r_64766_64795).trans <| segR (by decide) r_64795_64822

end PackLean.D44.Icoinico.KC
