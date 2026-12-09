-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f116 of the far segments 116 (v1.0.0 KR/Far116.lean), from the parts KR/Far116_q*.lean.
import PackLean.D44.Dodindod.KR.Far116_q0
import PackLean.D44.Dodindod.KR.Far116_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 108174 から歩 109191 まで（区間 30 本をつないだもの）。 -/
theorem f116 : (toks.drop 108174).foldl (wstepR P sbR) s_108174 = (toks.drop 109191).foldl (wstepR P sbR) s_109191 :=
  (segR (by decide) r_108174_108204).trans <| (segR (by decide) r_108204_108234).trans <| (segR (by decide) r_108234_108262).trans <| (segR (by decide) r_108262_108312).trans <| (segR (by decide) r_108312_108345).trans <| (segR (by decide) r_108345_108376).trans <| (segR (by decide) r_108376_108414).trans <| (segR (by decide) r_108414_108450).trans <| (segR (by decide) r_108450_108509).trans <| (segR (by decide) r_108509_108536).trans <| (segR (by decide) r_108536_108566).trans <| (segR (by decide) r_108566_108596).trans <| (segR (by decide) r_108596_108626).trans <| (segR (by decide) r_108626_108655).trans <| (segR (by decide) r_108655_108686).trans <| (segR (by decide) r_108686_108714).trans <| (segR (by decide) r_108714_108744).trans <| (segR (by decide) r_108744_108777).trans <| (segR (by decide) r_108777_108809).trans <| (segR (by decide) r_108809_108839).trans <| (segR (by decide) r_108839_108871).trans <| (segR (by decide) r_108871_108913).trans <| (segR (by decide) r_108913_108952).trans <| (segR (by decide) r_108952_108988).trans <| (segR (by decide) r_108988_109045).trans <| (segR (by decide) r_109045_109074).trans <| (segR (by decide) r_109074_109104).trans <| (segR (by decide) r_109104_109134).trans <| (segR (by decide) r_109134_109161).trans <| segR (by decide) r_109161_109191

end PackLean.D44.Dodindod.KC
