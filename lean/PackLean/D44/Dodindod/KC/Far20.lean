-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f20 of the far segments 20 (v1.0.0 KR/Far20.lean), from the parts KR/Far20_q*.lean.
import PackLean.D44.Dodindod.KR.Far20_q0
import PackLean.D44.Dodindod.KR.Far20_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 18997 から歩 19920 まで（区間 30 本をつないだもの）。 -/
theorem f20 : (toks.drop 18997).foldl (wstepR P sbR) s_18997 = (toks.drop 19920).foldl (wstepR P sbR) s_19920 :=
  (segR (by decide) r_18997_19023).trans <| (segR (by decide) r_19023_19051).trans <| (segR (by decide) r_19051_19086).trans <| (segR (by decide) r_19086_19115).trans <| (segR (by decide) r_19115_19145).trans <| (segR (by decide) r_19145_19175).trans <| (segR (by decide) r_19175_19206).trans <| (segR (by decide) r_19206_19233).trans <| (segR (by decide) r_19233_19266).trans <| (segR (by decide) r_19266_19298).trans <| (segR (by decide) r_19298_19329).trans <| (segR (by decide) r_19329_19359).trans <| (segR (by decide) r_19359_19390).trans <| (segR (by decide) r_19390_19420).trans <| (segR (by decide) r_19420_19449).trans <| (segR (by decide) r_19449_19480).trans <| (segR (by decide) r_19480_19518).trans <| (segR (by decide) r_19518_19550).trans <| (segR (by decide) r_19550_19581).trans <| (segR (by decide) r_19581_19617).trans <| (segR (by decide) r_19617_19649).trans <| (segR (by decide) r_19649_19679).trans <| (segR (by decide) r_19679_19710).trans <| (segR (by decide) r_19710_19737).trans <| (segR (by decide) r_19737_19769).trans <| (segR (by decide) r_19769_19798).trans <| (segR (by decide) r_19798_19829).trans <| (segR (by decide) r_19829_19855).trans <| (segR (by decide) r_19855_19889).trans <| segR (by decide) r_19889_19920

end PackLean.D44.Dodindod.KC
