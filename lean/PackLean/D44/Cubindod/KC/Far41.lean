-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f41 of the far segments 41 (v1.0.0 KR/Far41.lean), from the parts KR/Far41_q*.lean.
import PackLean.D44.Cubindod.KR.Far41_q0
import PackLean.D44.Cubindod.KR.Far41_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 37261 から歩 38181 まで（区間 30 本をつないだもの）。 -/
theorem f41 : (toks.drop 37261).foldl (wstepR P sbR) s_37261 = (toks.drop 38181).foldl (wstepR P sbR) s_38181 :=
  (segR (by decide) r_37261_37297).trans <| (segR (by decide) r_37297_37327).trans <| (segR (by decide) r_37327_37363).trans <| (segR (by decide) r_37363_37388).trans <| (segR (by decide) r_37388_37414).trans <| (segR (by decide) r_37414_37442).trans <| (segR (by decide) r_37442_37468).trans <| (segR (by decide) r_37468_37496).trans <| (segR (by decide) r_37496_37522).trans <| (segR (by decide) r_37522_37550).trans <| (segR (by decide) r_37550_37576).trans <| (segR (by decide) r_37576_37604).trans <| (segR (by decide) r_37604_37630).trans <| (segR (by decide) r_37630_37658).trans <| (segR (by decide) r_37658_37684).trans <| (segR (by decide) r_37684_37712).trans <| (segR (by decide) r_37712_37738).trans <| (segR (by decide) r_37738_37766).trans <| (segR (by decide) r_37766_37792).trans <| (segR (by decide) r_37792_37820).trans <| (segR (by decide) r_37820_37846).trans <| (segR (by decide) r_37846_37882).trans <| (segR (by decide) r_37882_37936).trans <| (segR (by decide) r_37936_37977).trans <| (segR (by decide) r_37977_38019).trans <| (segR (by decide) r_38019_38046).trans <| (segR (by decide) r_38046_38090).trans <| (segR (by decide) r_38090_38121).trans <| (segR (by decide) r_38121_38150).trans <| segR (by decide) r_38150_38181

end PackLean.D44.Cubindod.KC
