-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f105 of the far segments 105 (v1.0.0 KR/Far105.lean), from the parts KR/Far105_q*.lean.
import PackLean.D44.Dodindod.KR.Far105_q0
import PackLean.D44.Dodindod.KR.Far105_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 98238 から歩 99138 まで（区間 30 本をつないだもの）。 -/
theorem f105 : (toks.drop 98238).foldl (wstepR P sbR) s_98238 = (toks.drop 99138).foldl (wstepR P sbR) s_99138 :=
  (segR (by decide) r_98238_98267).trans <| (segR (by decide) r_98267_98296).trans <| (segR (by decide) r_98296_98329).trans <| (segR (by decide) r_98329_98357).trans <| (segR (by decide) r_98357_98387).trans <| (segR (by decide) r_98387_98419).trans <| (segR (by decide) r_98419_98447).trans <| (segR (by decide) r_98447_98476).trans <| (segR (by decide) r_98476_98508).trans <| (segR (by decide) r_98508_98539).trans <| (segR (by decide) r_98539_98568).trans <| (segR (by decide) r_98568_98596).trans <| (segR (by decide) r_98596_98629).trans <| (segR (by decide) r_98629_98657).trans <| (segR (by decide) r_98657_98688).trans <| (segR (by decide) r_98688_98716).trans <| (segR (by decide) r_98716_98749).trans <| (segR (by decide) r_98749_98780).trans <| (segR (by decide) r_98780_98809).trans <| (segR (by decide) r_98809_98839).trans <| (segR (by decide) r_98839_98868).trans <| (segR (by decide) r_98868_98898).trans <| (segR (by decide) r_98898_98926).trans <| (segR (by decide) r_98926_98961).trans <| (segR (by decide) r_98961_98989).trans <| (segR (by decide) r_98989_99021).trans <| (segR (by decide) r_99021_99049).trans <| (segR (by decide) r_99049_99081).trans <| (segR (by decide) r_99081_99110).trans <| segR (by decide) r_99110_99138

end PackLean.D44.Dodindod.KC
