-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f68 of the far segments 68 (v1.0.0 KR/Far68.lean), from the parts KR/Far68_q*.lean.
import PackLean.D44.Icoinico.KR.Far68_q0
import PackLean.D44.Icoinico.KR.Far68_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 62123 から歩 63024 まで（区間 30 本をつないだもの）。 -/
theorem f68 : (toks.drop 62123).foldl (wstepR P sbR) s_62123 = (toks.drop 63024).foldl (wstepR P sbR) s_63024 :=
  (segR (by decide) r_62123_62152).trans <| (segR (by decide) r_62152_62185).trans <| (segR (by decide) r_62185_62216).trans <| (segR (by decide) r_62216_62245).trans <| (segR (by decide) r_62245_62275).trans <| (segR (by decide) r_62275_62303).trans <| (segR (by decide) r_62303_62333).trans <| (segR (by decide) r_62333_62364).trans <| (segR (by decide) r_62364_62394).trans <| (segR (by decide) r_62394_62422).trans <| (segR (by decide) r_62422_62452).trans <| (segR (by decide) r_62452_62483).trans <| (segR (by decide) r_62483_62514).trans <| (segR (by decide) r_62514_62544).trans <| (segR (by decide) r_62544_62572).trans <| (segR (by decide) r_62572_62604).trans <| (segR (by decide) r_62604_62633).trans <| (segR (by decide) r_62633_62664).trans <| (segR (by decide) r_62664_62693).trans <| (segR (by decide) r_62693_62721).trans <| (segR (by decide) r_62721_62752).trans <| (segR (by decide) r_62752_62788).trans <| (segR (by decide) r_62788_62815).trans <| (segR (by decide) r_62815_62846).trans <| (segR (by decide) r_62846_62875).trans <| (segR (by decide) r_62875_62904).trans <| (segR (by decide) r_62904_62933).trans <| (segR (by decide) r_62933_62965).trans <| (segR (by decide) r_62965_62994).trans <| segR (by decide) r_62994_63024

end PackLean.D44.Icoinico.KC
