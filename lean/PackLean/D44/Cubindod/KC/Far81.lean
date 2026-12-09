-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f81 of the far segments 81 (v1.0.0 KR/Far81.lean), from the parts KR/Far81_q*.lean.
import PackLean.D44.Cubindod.KR.Far81_q0
import PackLean.D44.Cubindod.KR.Far81_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 73452 から歩 74352 まで（区間 30 本をつないだもの）。 -/
theorem f81 : (toks.drop 73452).foldl (wstepR P sbR) s_73452 = (toks.drop 74352).foldl (wstepR P sbR) s_74352 :=
  (segR (by decide) r_73452_73481).trans <| (segR (by decide) r_73481_73509).trans <| (segR (by decide) r_73509_73541).trans <| (segR (by decide) r_73541_73574).trans <| (segR (by decide) r_73574_73602).trans <| (segR (by decide) r_73602_73627).trans <| (segR (by decide) r_73627_73658).trans <| (segR (by decide) r_73658_73692).trans <| (segR (by decide) r_73692_73725).trans <| (segR (by decide) r_73725_73754).trans <| (segR (by decide) r_73754_73783).trans <| (segR (by decide) r_73783_73815).trans <| (segR (by decide) r_73815_73845).trans <| (segR (by decide) r_73845_73871).trans <| (segR (by decide) r_73871_73900).trans <| (segR (by decide) r_73900_73932).trans <| (segR (by decide) r_73932_73965).trans <| (segR (by decide) r_73965_73991).trans <| (segR (by decide) r_73991_74019).trans <| (segR (by decide) r_74019_74050).trans <| (segR (by decide) r_74050_74082).trans <| (segR (by decide) r_74082_74108).trans <| (segR (by decide) r_74108_74142).trans <| (segR (by decide) r_74142_74171).trans <| (segR (by decide) r_74171_74199).trans <| (segR (by decide) r_74199_74228).trans <| (segR (by decide) r_74228_74262).trans <| (segR (by decide) r_74262_74293).trans <| (segR (by decide) r_74293_74321).trans <| segR (by decide) r_74321_74352

end PackLean.D44.Cubindod.KC
