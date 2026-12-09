-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f70 of the far segments 70 (v1.0.0 KR/Far70.lean), from the parts KR/Far70_q*.lean.
import PackLean.D44.Cubindod.KR.Far70_q0
import PackLean.D44.Cubindod.KR.Far70_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 63568 から歩 64469 まで（区間 30 本をつないだもの）。 -/
theorem f70 : (toks.drop 63568).foldl (wstepR P sbR) s_63568 = (toks.drop 64469).foldl (wstepR P sbR) s_64469 :=
  (segR (by decide) r_63568_63599).trans <| (segR (by decide) r_63599_63628).trans <| (segR (by decide) r_63628_63658).trans <| (segR (by decide) r_63658_63692).trans <| (segR (by decide) r_63692_63718).trans <| (segR (by decide) r_63718_63750).trans <| (segR (by decide) r_63750_63780).trans <| (segR (by decide) r_63780_63809).trans <| (segR (by decide) r_63809_63836).trans <| (segR (by decide) r_63836_63867).trans <| (segR (by decide) r_63867_63901).trans <| (segR (by decide) r_63901_63925).trans <| (segR (by decide) r_63925_63958).trans <| (segR (by decide) r_63958_63985).trans <| (segR (by decide) r_63985_64022).trans <| (segR (by decide) r_64022_64048).trans <| (segR (by decide) r_64048_64077).trans <| (segR (by decide) r_64077_64110).trans <| (segR (by decide) r_64110_64137).trans <| (segR (by decide) r_64137_64167).trans <| (segR (by decide) r_64167_64198).trans <| (segR (by decide) r_64198_64227).trans <| (segR (by decide) r_64227_64258).trans <| (segR (by decide) r_64258_64287).trans <| (segR (by decide) r_64287_64319).trans <| (segR (by decide) r_64319_64345).trans <| (segR (by decide) r_64345_64376).trans <| (segR (by decide) r_64376_64405).trans <| (segR (by decide) r_64405_64441).trans <| segR (by decide) r_64441_64469

end PackLean.D44.Cubindod.KC
