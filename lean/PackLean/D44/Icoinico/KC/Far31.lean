-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f31 of the far segments 31 (v1.0.0 KR/Far31.lean), from the parts KR/Far31_q*.lean.
import PackLean.D44.Icoinico.KR.Far31_q0
import PackLean.D44.Icoinico.KR.Far31_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 28104 から歩 29001 まで（区間 30 本をつないだもの）。 -/
theorem f31 : (toks.drop 28104).foldl (wstepR P sbR) s_28104 = (toks.drop 29001).foldl (wstepR P sbR) s_29001 :=
  (segR (by decide) r_28104_28136).trans <| (segR (by decide) r_28136_28165).trans <| (segR (by decide) r_28165_28193).trans <| (segR (by decide) r_28193_28225).trans <| (segR (by decide) r_28225_28257).trans <| (segR (by decide) r_28257_28285).trans <| (segR (by decide) r_28285_28316).trans <| (segR (by decide) r_28316_28343).trans <| (segR (by decide) r_28343_28374).trans <| (segR (by decide) r_28374_28403).trans <| (segR (by decide) r_28403_28433).trans <| (segR (by decide) r_28433_28465).trans <| (segR (by decide) r_28465_28492).trans <| (segR (by decide) r_28492_28525).trans <| (segR (by decide) r_28525_28553).trans <| (segR (by decide) r_28553_28581).trans <| (segR (by decide) r_28581_28614).trans <| (segR (by decide) r_28614_28645).trans <| (segR (by decide) r_28645_28671).trans <| (segR (by decide) r_28671_28705).trans <| (segR (by decide) r_28705_28735).trans <| (segR (by decide) r_28735_28761).trans <| (segR (by decide) r_28761_28796).trans <| (segR (by decide) r_28796_28819).trans <| (segR (by decide) r_28819_28853).trans <| (segR (by decide) r_28853_28883).trans <| (segR (by decide) r_28883_28912).trans <| (segR (by decide) r_28912_28941).trans <| (segR (by decide) r_28941_28970).trans <| segR (by decide) r_28970_29001

end PackLean.D44.Icoinico.KC
