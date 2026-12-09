-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f51 of the far segments 51 (v1.0.0 KR/Far51.lean), from the parts KR/Far51_q*.lean.
import PackLean.D44.Dodindod.KR.Far51_q0
import PackLean.D44.Dodindod.KR.Far51_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 48118 から歩 49049 まで（区間 30 本をつないだもの）。 -/
theorem f51 : (toks.drop 48118).foldl (wstepR P sbR) s_48118 = (toks.drop 49049).foldl (wstepR P sbR) s_49049 :=
  (segR (by decide) r_48118_48150).trans <| (segR (by decide) r_48150_48179).trans <| (segR (by decide) r_48179_48208).trans <| (segR (by decide) r_48208_48238).trans <| (segR (by decide) r_48238_48267).trans <| (segR (by decide) r_48267_48299).trans <| (segR (by decide) r_48299_48328).trans <| (segR (by decide) r_48328_48358).trans <| (segR (by decide) r_48358_48385).trans <| (segR (by decide) r_48385_48418).trans <| (segR (by decide) r_48418_48446).trans <| (segR (by decide) r_48446_48477).trans <| (segR (by decide) r_48477_48503).trans <| (segR (by decide) r_48503_48536).trans <| (segR (by decide) r_48536_48565).trans <| (segR (by decide) r_48565_48601).trans <| (segR (by decide) r_48601_48639).trans <| (segR (by decide) r_48639_48677).trans <| (segR (by decide) r_48677_48721).trans <| (segR (by decide) r_48721_48752).trans <| (segR (by decide) r_48752_48781).trans <| (segR (by decide) r_48781_48812).trans <| (segR (by decide) r_48812_48843).trans <| (segR (by decide) r_48843_48869).trans <| (segR (by decide) r_48869_48902).trans <| (segR (by decide) r_48902_48932).trans <| (segR (by decide) r_48932_48960).trans <| (segR (by decide) r_48960_48991).trans <| (segR (by decide) r_48991_49020).trans <| segR (by decide) r_49020_49049

end PackLean.D44.Dodindod.KC
