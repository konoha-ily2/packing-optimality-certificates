-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f16 of the far segments 16 (v1.0.0 KR/Far16.lean), from the parts KR/Far16_q*.lean.
import PackLean.D44.Icoinico.KR.Far16_q0
import PackLean.D44.Icoinico.KR.Far16_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 14605 から歩 15503 まで（区間 30 本をつないだもの）。 -/
theorem f16 : (toks.drop 14605).foldl (wstepR P sbR) s_14605 = (toks.drop 15503).foldl (wstepR P sbR) s_15503 :=
  (segR (by decide) r_14605_14636).trans <| (segR (by decide) r_14636_14664).trans <| (segR (by decide) r_14664_14696).trans <| (segR (by decide) r_14696_14727).trans <| (segR (by decide) r_14727_14756).trans <| (segR (by decide) r_14756_14785).trans <| (segR (by decide) r_14785_14814).trans <| (segR (by decide) r_14814_14846).trans <| (segR (by decide) r_14846_14876).trans <| (segR (by decide) r_14876_14908).trans <| (segR (by decide) r_14908_14936).trans <| (segR (by decide) r_14936_14968).trans <| (segR (by decide) r_14968_14998).trans <| (segR (by decide) r_14998_15027).trans <| (segR (by decide) r_15027_15058).trans <| (segR (by decide) r_15058_15085).trans <| (segR (by decide) r_15085_15114).trans <| (segR (by decide) r_15114_15145).trans <| (segR (by decide) r_15145_15174).trans <| (segR (by decide) r_15174_15205).trans <| (segR (by decide) r_15205_15235).trans <| (segR (by decide) r_15235_15263).trans <| (segR (by decide) r_15263_15296).trans <| (segR (by decide) r_15296_15325).trans <| (segR (by decide) r_15325_15355).trans <| (segR (by decide) r_15355_15385).trans <| (segR (by decide) r_15385_15412).trans <| (segR (by decide) r_15412_15446).trans <| (segR (by decide) r_15446_15474).trans <| segR (by decide) r_15474_15503

end PackLean.D44.Icoinico.KC
