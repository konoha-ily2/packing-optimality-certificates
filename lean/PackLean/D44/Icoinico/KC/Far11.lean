-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f11 of the far segments 11 (v1.0.0 KR/Far11.lean), from the parts KR/Far11_q*.lean.
import PackLean.D44.Icoinico.KR.Far11_q0
import PackLean.D44.Icoinico.KR.Far11_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 10107 から歩 11007 まで（区間 30 本をつないだもの）。 -/
theorem f11 : (toks.drop 10107).foldl (wstepR P sbR) s_10107 = (toks.drop 11007).foldl (wstepR P sbR) s_11007 :=
  (segR (by decide) r_10107_10138).trans <| (segR (by decide) r_10138_10166).trans <| (segR (by decide) r_10166_10198).trans <| (segR (by decide) r_10198_10227).trans <| (segR (by decide) r_10227_10255).trans <| (segR (by decide) r_10255_10286).trans <| (segR (by decide) r_10286_10317).trans <| (segR (by decide) r_10317_10348).trans <| (segR (by decide) r_10348_10376).trans <| (segR (by decide) r_10376_10406).trans <| (segR (by decide) r_10406_10435).trans <| (segR (by decide) r_10435_10465).trans <| (segR (by decide) r_10465_10495).trans <| (segR (by decide) r_10495_10526).trans <| (segR (by decide) r_10526_10554).trans <| (segR (by decide) r_10554_10586).trans <| (segR (by decide) r_10586_10616).trans <| (segR (by decide) r_10616_10647).trans <| (segR (by decide) r_10647_10675).trans <| (segR (by decide) r_10675_10708).trans <| (segR (by decide) r_10708_10737).trans <| (segR (by decide) r_10737_10766).trans <| (segR (by decide) r_10766_10795).trans <| (segR (by decide) r_10795_10825).trans <| (segR (by decide) r_10825_10856).trans <| (segR (by decide) r_10856_10883).trans <| (segR (by decide) r_10883_10919).trans <| (segR (by decide) r_10919_10947).trans <| (segR (by decide) r_10947_10974).trans <| segR (by decide) r_10974_11007

end PackLean.D44.Icoinico.KC
