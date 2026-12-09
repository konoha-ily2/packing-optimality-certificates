-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f50 of the far segments 50 (v1.0.0 KR/Far50.lean), from the parts KR/Far50_q*.lean.
import PackLean.D44.Cubindod.KR.Far50_q0
import PackLean.D44.Cubindod.KR.Far50_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 45542 から歩 46441 まで（区間 30 本をつないだもの）。 -/
theorem f50 : (toks.drop 45542).foldl (wstepR P sbR) s_45542 = (toks.drop 46441).foldl (wstepR P sbR) s_46441 :=
  (segR (by decide) r_45542_45571).trans <| (segR (by decide) r_45571_45601).trans <| (segR (by decide) r_45601_45630).trans <| (segR (by decide) r_45630_45660).trans <| (segR (by decide) r_45660_45691).trans <| (segR (by decide) r_45691_45719).trans <| (segR (by decide) r_45719_45748).trans <| (segR (by decide) r_45748_45780).trans <| (segR (by decide) r_45780_45809).trans <| (segR (by decide) r_45809_45838).trans <| (segR (by decide) r_45838_45871).trans <| (segR (by decide) r_45871_45896).trans <| (segR (by decide) r_45896_45928).trans <| (segR (by decide) r_45928_45960).trans <| (segR (by decide) r_45960_45987).trans <| (segR (by decide) r_45987_46020).trans <| (segR (by decide) r_46020_46050).trans <| (segR (by decide) r_46050_46081).trans <| (segR (by decide) r_46081_46113).trans <| (segR (by decide) r_46113_46139).trans <| (segR (by decide) r_46139_46169).trans <| (segR (by decide) r_46169_46198).trans <| (segR (by decide) r_46198_46228).trans <| (segR (by decide) r_46228_46257).trans <| (segR (by decide) r_46257_46291).trans <| (segR (by decide) r_46291_46320).trans <| (segR (by decide) r_46320_46352).trans <| (segR (by decide) r_46352_46381).trans <| (segR (by decide) r_46381_46415).trans <| segR (by decide) r_46415_46441

end PackLean.D44.Cubindod.KC
