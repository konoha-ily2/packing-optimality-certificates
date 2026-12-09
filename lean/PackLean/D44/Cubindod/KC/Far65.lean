-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f65 of the far segments 65 (v1.0.0 KR/Far65.lean), from the parts KR/Far65_q*.lean.
import PackLean.D44.Cubindod.KR.Far65_q0
import PackLean.D44.Cubindod.KR.Far65_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 59070 から歩 59974 まで（区間 30 本をつないだもの）。 -/
theorem f65 : (toks.drop 59070).foldl (wstepR P sbR) s_59070 = (toks.drop 59974).foldl (wstepR P sbR) s_59974 :=
  (segR (by decide) r_59070_59101).trans <| (segR (by decide) r_59101_59131).trans <| (segR (by decide) r_59131_59161).trans <| (segR (by decide) r_59161_59192).trans <| (segR (by decide) r_59192_59221).trans <| (segR (by decide) r_59221_59253).trans <| (segR (by decide) r_59253_59280).trans <| (segR (by decide) r_59280_59310).trans <| (segR (by decide) r_59310_59342).trans <| (segR (by decide) r_59342_59374).trans <| (segR (by decide) r_59374_59402).trans <| (segR (by decide) r_59402_59433).trans <| (segR (by decide) r_59433_59463).trans <| (segR (by decide) r_59463_59493).trans <| (segR (by decide) r_59493_59524).trans <| (segR (by decide) r_59524_59552).trans <| (segR (by decide) r_59552_59583).trans <| (segR (by decide) r_59583_59612).trans <| (segR (by decide) r_59612_59643).trans <| (segR (by decide) r_59643_59672).trans <| (segR (by decide) r_59672_59702).trans <| (segR (by decide) r_59702_59733).trans <| (segR (by decide) r_59733_59764).trans <| (segR (by decide) r_59764_59798).trans <| (segR (by decide) r_59798_59825).trans <| (segR (by decide) r_59825_59853).trans <| (segR (by decide) r_59853_59885).trans <| (segR (by decide) r_59885_59914).trans <| (segR (by decide) r_59914_59946).trans <| segR (by decide) r_59946_59974

end PackLean.D44.Cubindod.KC
