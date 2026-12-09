-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f23 of the far segments 23 (v1.0.0 KR/Far23.lean), from the parts KR/Far23_q*.lean.
import PackLean.D44.Icoinico.KR.Far23_q0
import PackLean.D44.Icoinico.KR.Far23_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 20906 から歩 21805 まで（区間 30 本をつないだもの）。 -/
theorem f23 : (toks.drop 20906).foldl (wstepR P sbR) s_20906 = (toks.drop 21805).foldl (wstepR P sbR) s_21805 :=
  (segR (by decide) r_20906_20933).trans <| (segR (by decide) r_20933_20967).trans <| (segR (by decide) r_20967_20998).trans <| (segR (by decide) r_20998_21029).trans <| (segR (by decide) r_21029_21054).trans <| (segR (by decide) r_21054_21086).trans <| (segR (by decide) r_21086_21115).trans <| (segR (by decide) r_21115_21146).trans <| (segR (by decide) r_21146_21176).trans <| (segR (by decide) r_21176_21205).trans <| (segR (by decide) r_21205_21233).trans <| (segR (by decide) r_21233_21264).trans <| (segR (by decide) r_21264_21296).trans <| (segR (by decide) r_21296_21328).trans <| (segR (by decide) r_21328_21358).trans <| (segR (by decide) r_21358_21385).trans <| (segR (by decide) r_21385_21415).trans <| (segR (by decide) r_21415_21448).trans <| (segR (by decide) r_21448_21477).trans <| (segR (by decide) r_21477_21508).trans <| (segR (by decide) r_21508_21535).trans <| (segR (by decide) r_21535_21566).trans <| (segR (by decide) r_21566_21597).trans <| (segR (by decide) r_21597_21626).trans <| (segR (by decide) r_21626_21656).trans <| (segR (by decide) r_21656_21684).trans <| (segR (by decide) r_21684_21716).trans <| (segR (by decide) r_21716_21746).trans <| (segR (by decide) r_21746_21773).trans <| segR (by decide) r_21773_21805

end PackLean.D44.Icoinico.KC
