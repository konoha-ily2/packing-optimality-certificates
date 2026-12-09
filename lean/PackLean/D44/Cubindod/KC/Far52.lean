-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f52 of the far segments 52 (v1.0.0 KR/Far52.lean), from the parts KR/Far52_q*.lean.
import PackLean.D44.Cubindod.KR.Far52_q0
import PackLean.D44.Cubindod.KR.Far52_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 47346 から歩 48244 まで（区間 30 本をつないだもの）。 -/
theorem f52 : (toks.drop 47346).foldl (wstepR P sbR) s_47346 = (toks.drop 48244).foldl (wstepR P sbR) s_48244 :=
  (segR (by decide) r_47346_47373).trans <| (segR (by decide) r_47373_47404).trans <| (segR (by decide) r_47404_47434).trans <| (segR (by decide) r_47434_47463).trans <| (segR (by decide) r_47463_47492).trans <| (segR (by decide) r_47492_47524).trans <| (segR (by decide) r_47524_47554).trans <| (segR (by decide) r_47554_47583).trans <| (segR (by decide) r_47583_47615).trans <| (segR (by decide) r_47615_47642).trans <| (segR (by decide) r_47642_47671).trans <| (segR (by decide) r_47671_47702).trans <| (segR (by decide) r_47702_47732).trans <| (segR (by decide) r_47732_47765).trans <| (segR (by decide) r_47765_47794).trans <| (segR (by decide) r_47794_47823).trans <| (segR (by decide) r_47823_47854).trans <| (segR (by decide) r_47854_47886).trans <| (segR (by decide) r_47886_47914).trans <| (segR (by decide) r_47914_47943).trans <| (segR (by decide) r_47943_47972).trans <| (segR (by decide) r_47972_48006).trans <| (segR (by decide) r_48006_48034).trans <| (segR (by decide) r_48034_48066).trans <| (segR (by decide) r_48066_48095).trans <| (segR (by decide) r_48095_48129).trans <| (segR (by decide) r_48129_48155).trans <| (segR (by decide) r_48155_48186).trans <| (segR (by decide) r_48186_48216).trans <| segR (by decide) r_48216_48244

end PackLean.D44.Cubindod.KC
