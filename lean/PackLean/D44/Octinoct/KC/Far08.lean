-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f08 of the far segments 08 (v1.0.0 KR/Far08.lean), from the parts KR/Far08_q*.lean.
import PackLean.D44.Octinoct.KR.Far08_q0
import PackLean.D44.Octinoct.KR.Far08_q1

namespace PackLean.D44.Octinoct.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
/-- 歩 7516 から歩 8416 まで（区間 30 本をつないだもの）。 -/
theorem f08 : (toks.drop 7516).foldl (wstepR P sbR) s_7516 = (toks.drop 8416).foldl (wstepR P sbR) s_8416 :=
  (segR (by decide) r_7516_7545).trans <| (segR (by decide) r_7545_7574).trans <| (segR (by decide) r_7574_7605).trans <| (segR (by decide) r_7605_7638).trans <| (segR (by decide) r_7638_7666).trans <| (segR (by decide) r_7666_7696).trans <| (segR (by decide) r_7696_7726).trans <| (segR (by decide) r_7726_7756).trans <| (segR (by decide) r_7756_7784).trans <| (segR (by decide) r_7784_7816).trans <| (segR (by decide) r_7816_7842).trans <| (segR (by decide) r_7842_7875).trans <| (segR (by decide) r_7875_7905).trans <| (segR (by decide) r_7905_7933).trans <| (segR (by decide) r_7933_7964).trans <| (segR (by decide) r_7964_7994).trans <| (segR (by decide) r_7994_8027).trans <| (segR (by decide) r_8027_8057).trans <| (segR (by decide) r_8057_8087).trans <| (segR (by decide) r_8087_8116).trans <| (segR (by decide) r_8116_8147).trans <| (segR (by decide) r_8147_8173).trans <| (segR (by decide) r_8173_8208).trans <| (segR (by decide) r_8208_8239).trans <| (segR (by decide) r_8239_8266).trans <| (segR (by decide) r_8266_8296).trans <| (segR (by decide) r_8296_8329).trans <| (segR (by decide) r_8329_8355).trans <| (segR (by decide) r_8355_8382).trans <| segR (by decide) r_8382_8416

end PackLean.D44.Octinoct.KC
