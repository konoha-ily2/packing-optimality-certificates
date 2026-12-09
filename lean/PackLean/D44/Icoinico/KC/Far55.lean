-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f55 of the far segments 55 (v1.0.0 KR/Far55.lean), from the parts KR/Far55_q*.lean.
import PackLean.D44.Icoinico.KR.Far55_q0
import PackLean.D44.Icoinico.KR.Far55_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 50294 から歩 51197 まで（区間 30 本をつないだもの）。 -/
theorem f55 : (toks.drop 50294).foldl (wstepR P sbR) s_50294 = (toks.drop 51197).foldl (wstepR P sbR) s_51197 :=
  (segR (by decide) r_50294_50323).trans <| (segR (by decide) r_50323_50351).trans <| (segR (by decide) r_50351_50381).trans <| (segR (by decide) r_50381_50414).trans <| (segR (by decide) r_50414_50444).trans <| (segR (by decide) r_50444_50471).trans <| (segR (by decide) r_50471_50499).trans <| (segR (by decide) r_50499_50533).trans <| (segR (by decide) r_50533_50564).trans <| (segR (by decide) r_50564_50592).trans <| (segR (by decide) r_50592_50624).trans <| (segR (by decide) r_50624_50648).trans <| (segR (by decide) r_50648_50680).trans <| (segR (by decide) r_50680_50707).trans <| (segR (by decide) r_50707_50744).trans <| (segR (by decide) r_50744_50774).trans <| (segR (by decide) r_50774_50805).trans <| (segR (by decide) r_50805_50834).trans <| (segR (by decide) r_50834_50865).trans <| (segR (by decide) r_50865_50894).trans <| (segR (by decide) r_50894_50925).trans <| (segR (by decide) r_50925_50955).trans <| (segR (by decide) r_50955_50983).trans <| (segR (by decide) r_50983_51015).trans <| (segR (by decide) r_51015_51042).trans <| (segR (by decide) r_51042_51073).trans <| (segR (by decide) r_51073_51102).trans <| (segR (by decide) r_51102_51137).trans <| (segR (by decide) r_51137_51167).trans <| segR (by decide) r_51167_51197

end PackLean.D44.Icoinico.KC
