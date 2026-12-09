-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f06 of the far segments 06 (v1.0.0 KR/Far06.lean), from the parts KR/Far06_q*.lean.
import PackLean.D44.Dodindod.KR.Far06_q0
import PackLean.D44.Dodindod.KR.Far06_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 5902 から歩 6806 まで（区間 30 本をつないだもの）。 -/
theorem f06 : (toks.drop 5902).foldl (wstepR P sbR) s_5902 = (toks.drop 6806).foldl (wstepR P sbR) s_6806 :=
  (segR (by decide) r_5902_5935).trans <| (segR (by decide) r_5935_5963).trans <| (segR (by decide) r_5963_5994).trans <| (segR (by decide) r_5994_6024).trans <| (segR (by decide) r_6024_6055).trans <| (segR (by decide) r_6055_6085).trans <| (segR (by decide) r_6085_6114).trans <| (segR (by decide) r_6114_6144).trans <| (segR (by decide) r_6144_6174).trans <| (segR (by decide) r_6174_6203).trans <| (segR (by decide) r_6203_6236).trans <| (segR (by decide) r_6236_6264).trans <| (segR (by decide) r_6264_6295).trans <| (segR (by decide) r_6295_6324).trans <| (segR (by decide) r_6324_6354).trans <| (segR (by decide) r_6354_6384).trans <| (segR (by decide) r_6384_6415).trans <| (segR (by decide) r_6415_6444).trans <| (segR (by decide) r_6444_6474).trans <| (segR (by decide) r_6474_6505).trans <| (segR (by decide) r_6505_6533).trans <| (segR (by decide) r_6533_6564).trans <| (segR (by decide) r_6564_6595).trans <| (segR (by decide) r_6595_6626).trans <| (segR (by decide) r_6626_6656).trans <| (segR (by decide) r_6656_6686).trans <| (segR (by decide) r_6686_6715).trans <| (segR (by decide) r_6715_6744).trans <| (segR (by decide) r_6744_6775).trans <| segR (by decide) r_6775_6806

end PackLean.D44.Dodindod.KC
