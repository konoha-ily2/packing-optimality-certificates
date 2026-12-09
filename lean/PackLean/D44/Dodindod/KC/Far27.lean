-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f27 of the far segments 27 (v1.0.0 KR/Far27.lean), from the parts KR/Far27_q*.lean.
import PackLean.D44.Dodindod.KR.Far27_q0
import PackLean.D44.Dodindod.KR.Far27_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 25355 から歩 26256 まで（区間 30 本をつないだもの）。 -/
theorem f27 : (toks.drop 25355).foldl (wstepR P sbR) s_25355 = (toks.drop 26256).foldl (wstepR P sbR) s_26256 :=
  (segR (by decide) r_25355_25389).trans <| (segR (by decide) r_25389_25415).trans <| (segR (by decide) r_25415_25452).trans <| (segR (by decide) r_25452_25481).trans <| (segR (by decide) r_25481_25511).trans <| (segR (by decide) r_25511_25543).trans <| (segR (by decide) r_25543_25572).trans <| (segR (by decide) r_25572_25602).trans <| (segR (by decide) r_25602_25632).trans <| (segR (by decide) r_25632_25662).trans <| (segR (by decide) r_25662_25692).trans <| (segR (by decide) r_25692_25722).trans <| (segR (by decide) r_25722_25748).trans <| (segR (by decide) r_25748_25784).trans <| (segR (by decide) r_25784_25812).trans <| (segR (by decide) r_25812_25840).trans <| (segR (by decide) r_25840_25869).trans <| (segR (by decide) r_25869_25898).trans <| (segR (by decide) r_25898_25930).trans <| (segR (by decide) r_25930_25958).trans <| (segR (by decide) r_25958_25992).trans <| (segR (by decide) r_25992_26020).trans <| (segR (by decide) r_26020_26050).trans <| (segR (by decide) r_26050_26080).trans <| (segR (by decide) r_26080_26107).trans <| (segR (by decide) r_26107_26142).trans <| (segR (by decide) r_26142_26167).trans <| (segR (by decide) r_26167_26197).trans <| (segR (by decide) r_26197_26224).trans <| segR (by decide) r_26224_26256

end PackLean.D44.Dodindod.KC
