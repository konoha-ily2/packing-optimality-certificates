-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f93 of the far segments 93 (v1.0.0 KR/Far93.lean), from the parts KR/Far93_q*.lean.
import PackLean.D44.Cubindod.KR.Far93_q0
import PackLean.D44.Cubindod.KR.Far93_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 84232 から歩 85136 まで（区間 30 本をつないだもの）。 -/
theorem f93 : (toks.drop 84232).foldl (wstepR P sbR) s_84232 = (toks.drop 85136).foldl (wstepR P sbR) s_85136 :=
  (segR (by decide) r_84232_84265).trans <| (segR (by decide) r_84265_84292).trans <| (segR (by decide) r_84292_84326).trans <| (segR (by decide) r_84326_84357).trans <| (segR (by decide) r_84357_84386).trans <| (segR (by decide) r_84386_84414).trans <| (segR (by decide) r_84414_84449).trans <| (segR (by decide) r_84449_84476).trans <| (segR (by decide) r_84476_84509).trans <| (segR (by decide) r_84509_84538).trans <| (segR (by decide) r_84538_84565).trans <| (segR (by decide) r_84565_84595).trans <| (segR (by decide) r_84595_84623).trans <| (segR (by decide) r_84623_84657).trans <| (segR (by decide) r_84657_84686).trans <| (segR (by decide) r_84686_84718).trans <| (segR (by decide) r_84718_84750).trans <| (segR (by decide) r_84750_84778).trans <| (segR (by decide) r_84778_84806).trans <| (segR (by decide) r_84806_84836).trans <| (segR (by decide) r_84836_84864).trans <| (segR (by decide) r_84864_84896).trans <| (segR (by decide) r_84896_84928).trans <| (segR (by decide) r_84928_84958).trans <| (segR (by decide) r_84958_84985).trans <| (segR (by decide) r_84985_85018).trans <| (segR (by decide) r_85018_85048).trans <| (segR (by decide) r_85048_85075).trans <| (segR (by decide) r_85075_85105).trans <| segR (by decide) r_85105_85136

end PackLean.D44.Cubindod.KC
