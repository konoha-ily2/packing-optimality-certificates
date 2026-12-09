-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f48 of the far segments 48 (v1.0.0 KR/Far48.lean), from the parts KR/Far48_q*.lean.
import PackLean.D44.Dodindod.KR.Far48_q0
import PackLean.D44.Dodindod.KR.Far48_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 45408 から歩 46305 まで（区間 30 本をつないだもの）。 -/
theorem f48 : (toks.drop 45408).foldl (wstepR P sbR) s_45408 = (toks.drop 46305).foldl (wstepR P sbR) s_46305 :=
  (segR (by decide) r_45408_45434).trans <| (segR (by decide) r_45434_45464).trans <| (segR (by decide) r_45464_45498).trans <| (segR (by decide) r_45498_45529).trans <| (segR (by decide) r_45529_45557).trans <| (segR (by decide) r_45557_45587).trans <| (segR (by decide) r_45587_45616).trans <| (segR (by decide) r_45616_45643).trans <| (segR (by decide) r_45643_45674).trans <| (segR (by decide) r_45674_45702).trans <| (segR (by decide) r_45702_45735).trans <| (segR (by decide) r_45735_45766).trans <| (segR (by decide) r_45766_45794).trans <| (segR (by decide) r_45794_45827).trans <| (segR (by decide) r_45827_45856).trans <| (segR (by decide) r_45856_45886).trans <| (segR (by decide) r_45886_45915).trans <| (segR (by decide) r_45915_45945).trans <| (segR (by decide) r_45945_45976).trans <| (segR (by decide) r_45976_46004).trans <| (segR (by decide) r_46004_46035).trans <| (segR (by decide) r_46035_46065).trans <| (segR (by decide) r_46065_46094).trans <| (segR (by decide) r_46094_46125).trans <| (segR (by decide) r_46125_46155).trans <| (segR (by decide) r_46155_46186).trans <| (segR (by decide) r_46186_46214).trans <| (segR (by decide) r_46214_46243).trans <| (segR (by decide) r_46243_46275).trans <| segR (by decide) r_46275_46305

end PackLean.D44.Dodindod.KC
