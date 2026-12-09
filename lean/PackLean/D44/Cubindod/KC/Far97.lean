-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f97 of the far segments 97 (v1.0.0 KR/Far97.lean), from the parts KR/Far97_q*.lean.
import PackLean.D44.Cubindod.KR.Far97_q0
import PackLean.D44.Cubindod.KR.Far97_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 87864 から歩 88930 まで（区間 30 本をつないだもの）。 -/
theorem f97 : (toks.drop 87864).foldl (wstepR P sbR) s_87864 = (toks.drop 88930).foldl (wstepR P sbR) s_88930 :=
  (segR (by decide) r_87864_87897).trans <| (segR (by decide) r_87897_87935).trans <| (segR (by decide) r_87935_87965).trans <| (segR (by decide) r_87965_87994).trans <| (segR (by decide) r_87994_88033).trans <| (segR (by decide) r_88033_88069).trans <| (segR (by decide) r_88069_88097).trans <| (segR (by decide) r_88097_88129).trans <| (segR (by decide) r_88129_88155).trans <| (segR (by decide) r_88155_88186).trans <| (segR (by decide) r_88186_88217).trans <| (segR (by decide) r_88217_88243).trans <| (segR (by decide) r_88243_88276).trans <| (segR (by decide) r_88276_88308).trans <| (segR (by decide) r_88308_88344).trans <| (segR (by decide) r_88344_88382).trans <| (segR (by decide) r_88382_88419).trans <| (segR (by decide) r_88419_88454).trans <| (segR (by decide) r_88454_88485).trans <| (segR (by decide) r_88485_88527).trans <| (segR (by decide) r_88527_88668).trans <| (segR (by decide) r_88668_88695).trans <| (segR (by decide) r_88695_88724).trans <| (segR (by decide) r_88724_88751).trans <| (segR (by decide) r_88751_88785).trans <| (segR (by decide) r_88785_88812).trans <| (segR (by decide) r_88812_88841).trans <| (segR (by decide) r_88841_88867).trans <| (segR (by decide) r_88867_88902).trans <| segR (by decide) r_88902_88930

end PackLean.D44.Cubindod.KC
