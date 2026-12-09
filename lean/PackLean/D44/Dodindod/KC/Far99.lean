-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f99 of the far segments 99 (v1.0.0 KR/Far99.lean), from the parts KR/Far99_q*.lean.
import PackLean.D44.Dodindod.KR.Far99_q0
import PackLean.D44.Dodindod.KR.Far99_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 92821 から歩 93728 まで（区間 30 本をつないだもの）。 -/
theorem f99 : (toks.drop 92821).foldl (wstepR P sbR) s_92821 = (toks.drop 93728).foldl (wstepR P sbR) s_93728 :=
  (segR (by decide) r_92821_92850).trans <| (segR (by decide) r_92850_92882).trans <| (segR (by decide) r_92882_92912).trans <| (segR (by decide) r_92912_92942).trans <| (segR (by decide) r_92942_92972).trans <| (segR (by decide) r_92972_93003).trans <| (segR (by decide) r_93003_93035).trans <| (segR (by decide) r_93035_93061).trans <| (segR (by decide) r_93061_93092).trans <| (segR (by decide) r_93092_93121).trans <| (segR (by decide) r_93121_93153).trans <| (segR (by decide) r_93153_93179).trans <| (segR (by decide) r_93179_93209).trans <| (segR (by decide) r_93209_93241).trans <| (segR (by decide) r_93241_93273).trans <| (segR (by decide) r_93273_93303).trans <| (segR (by decide) r_93303_93338).trans <| (segR (by decide) r_93338_93366).trans <| (segR (by decide) r_93366_93397).trans <| (segR (by decide) r_93397_93426).trans <| (segR (by decide) r_93426_93459).trans <| (segR (by decide) r_93459_93488).trans <| (segR (by decide) r_93488_93518).trans <| (segR (by decide) r_93518_93548).trans <| (segR (by decide) r_93548_93578).trans <| (segR (by decide) r_93578_93611).trans <| (segR (by decide) r_93611_93641).trans <| (segR (by decide) r_93641_93669).trans <| (segR (by decide) r_93669_93699).trans <| segR (by decide) r_93699_93728

end PackLean.D44.Dodindod.KC
