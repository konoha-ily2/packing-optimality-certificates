-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f12 of the far segments 12 (v1.0.0 KR/Far12.lean), from the parts KR/Far12_q*.lean.
import PackLean.D44.Dodindod.KR.Far12_q0
import PackLean.D44.Dodindod.KR.Far12_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 11303 から歩 12201 まで（区間 30 本をつないだもの）。 -/
theorem f12 : (toks.drop 11303).foldl (wstepR P sbR) s_11303 = (toks.drop 12201).foldl (wstepR P sbR) s_12201 :=
  (segR (by decide) r_11303_11333).trans <| (segR (by decide) r_11333_11366).trans <| (segR (by decide) r_11366_11397).trans <| (segR (by decide) r_11397_11425).trans <| (segR (by decide) r_11425_11455).trans <| (segR (by decide) r_11455_11487).trans <| (segR (by decide) r_11487_11515).trans <| (segR (by decide) r_11515_11546).trans <| (segR (by decide) r_11546_11577).trans <| (segR (by decide) r_11577_11604).trans <| (segR (by decide) r_11604_11637).trans <| (segR (by decide) r_11637_11666).trans <| (segR (by decide) r_11666_11697).trans <| (segR (by decide) r_11697_11726).trans <| (segR (by decide) r_11726_11756).trans <| (segR (by decide) r_11756_11787).trans <| (segR (by decide) r_11787_11816).trans <| (segR (by decide) r_11816_11844).trans <| (segR (by decide) r_11844_11873).trans <| (segR (by decide) r_11873_11903).trans <| (segR (by decide) r_11903_11935).trans <| (segR (by decide) r_11935_11968).trans <| (segR (by decide) r_11968_11996).trans <| (segR (by decide) r_11996_12027).trans <| (segR (by decide) r_12027_12058).trans <| (segR (by decide) r_12058_12084).trans <| (segR (by decide) r_12084_12117).trans <| (segR (by decide) r_12117_12144).trans <| (segR (by decide) r_12144_12175).trans <| segR (by decide) r_12175_12201

end PackLean.D44.Dodindod.KC
