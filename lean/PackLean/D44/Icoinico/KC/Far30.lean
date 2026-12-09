-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f30 of the far segments 30 (v1.0.0 KR/Far30.lean), from the parts KR/Far30_q*.lean.
import PackLean.D44.Icoinico.KR.Far30_q0
import PackLean.D44.Icoinico.KR.Far30_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 27205 から歩 28104 まで（区間 30 本をつないだもの）。 -/
theorem f30 : (toks.drop 27205).foldl (wstepR P sbR) s_27205 = (toks.drop 28104).foldl (wstepR P sbR) s_28104 :=
  (segR (by decide) r_27205_27237).trans <| (segR (by decide) r_27237_27264).trans <| (segR (by decide) r_27264_27294).trans <| (segR (by decide) r_27294_27323).trans <| (segR (by decide) r_27323_27353).trans <| (segR (by decide) r_27353_27388).trans <| (segR (by decide) r_27388_27417).trans <| (segR (by decide) r_27417_27448).trans <| (segR (by decide) r_27448_27474).trans <| (segR (by decide) r_27474_27505).trans <| (segR (by decide) r_27505_27534).trans <| (segR (by decide) r_27534_27563).trans <| (segR (by decide) r_27563_27595).trans <| (segR (by decide) r_27595_27623).trans <| (segR (by decide) r_27623_27651).trans <| (segR (by decide) r_27651_27684).trans <| (segR (by decide) r_27684_27715).trans <| (segR (by decide) r_27715_27743).trans <| (segR (by decide) r_27743_27775).trans <| (segR (by decide) r_27775_27803).trans <| (segR (by decide) r_27803_27832).trans <| (segR (by decide) r_27832_27864).trans <| (segR (by decide) r_27864_27890).trans <| (segR (by decide) r_27890_27919).trans <| (segR (by decide) r_27919_27957).trans <| (segR (by decide) r_27957_27987).trans <| (segR (by decide) r_27987_28015).trans <| (segR (by decide) r_28015_28044).trans <| (segR (by decide) r_28044_28077).trans <| segR (by decide) r_28077_28104

end PackLean.D44.Icoinico.KC
