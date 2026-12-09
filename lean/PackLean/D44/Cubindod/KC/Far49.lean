-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f49 of the far segments 49 (v1.0.0 KR/Far49.lean), from the parts KR/Far49_q*.lean.
import PackLean.D44.Cubindod.KR.Far49_q0
import PackLean.D44.Cubindod.KR.Far49_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 44639 から歩 45542 まで（区間 30 本をつないだもの）。 -/
theorem f49 : (toks.drop 44639).foldl (wstepR P sbR) s_44639 = (toks.drop 45542).foldl (wstepR P sbR) s_45542 :=
  (segR (by decide) r_44639_44666).trans <| (segR (by decide) r_44666_44696).trans <| (segR (by decide) r_44696_44730).trans <| (segR (by decide) r_44730_44757).trans <| (segR (by decide) r_44757_44788).trans <| (segR (by decide) r_44788_44819).trans <| (segR (by decide) r_44819_44847).trans <| (segR (by decide) r_44847_44876).trans <| (segR (by decide) r_44876_44909).trans <| (segR (by decide) r_44909_44937).trans <| (segR (by decide) r_44937_44968).trans <| (segR (by decide) r_44968_44997).trans <| (segR (by decide) r_44997_45026).trans <| (segR (by decide) r_45026_45056).trans <| (segR (by decide) r_45056_45087).trans <| (segR (by decide) r_45087_45117).trans <| (segR (by decide) r_45117_45148).trans <| (segR (by decide) r_45148_45177).trans <| (segR (by decide) r_45177_45210).trans <| (segR (by decide) r_45210_45238).trans <| (segR (by decide) r_45238_45268).trans <| (segR (by decide) r_45268_45299).trans <| (segR (by decide) r_45299_45329).trans <| (segR (by decide) r_45329_45357).trans <| (segR (by decide) r_45357_45385).trans <| (segR (by decide) r_45385_45419).trans <| (segR (by decide) r_45419_45450).trans <| (segR (by decide) r_45450_45482).trans <| (segR (by decide) r_45482_45508).trans <| segR (by decide) r_45508_45542

end PackLean.D44.Cubindod.KC
