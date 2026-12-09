-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f49 of the far segments 49 (v1.0.0 KR/Far49.lean), from the parts KR/Far49_q*.lean.
import PackLean.D44.Dodindod.KR.Far49_q0
import PackLean.D44.Dodindod.KR.Far49_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 46305 から歩 47206 まで（区間 30 本をつないだもの）。 -/
theorem f49 : (toks.drop 46305).foldl (wstepR P sbR) s_46305 = (toks.drop 47206).foldl (wstepR P sbR) s_47206 :=
  (segR (by decide) r_46305_46335).trans <| (segR (by decide) r_46335_46365).trans <| (segR (by decide) r_46365_46394).trans <| (segR (by decide) r_46394_46424).trans <| (segR (by decide) r_46424_46456).trans <| (segR (by decide) r_46456_46485).trans <| (segR (by decide) r_46485_46517).trans <| (segR (by decide) r_46517_46547).trans <| (segR (by decide) r_46547_46575).trans <| (segR (by decide) r_46575_46605).trans <| (segR (by decide) r_46605_46637).trans <| (segR (by decide) r_46637_46666).trans <| (segR (by decide) r_46666_46693).trans <| (segR (by decide) r_46693_46727).trans <| (segR (by decide) r_46727_46756).trans <| (segR (by decide) r_46756_46784).trans <| (segR (by decide) r_46784_46815).trans <| (segR (by decide) r_46815_46845).trans <| (segR (by decide) r_46845_46875).trans <| (segR (by decide) r_46875_46906).trans <| (segR (by decide) r_46906_46934).trans <| (segR (by decide) r_46934_46965).trans <| (segR (by decide) r_46965_46993).trans <| (segR (by decide) r_46993_47026).trans <| (segR (by decide) r_47026_47053).trans <| (segR (by decide) r_47053_47083).trans <| (segR (by decide) r_47083_47118).trans <| (segR (by decide) r_47118_47148).trans <| (segR (by decide) r_47148_47175).trans <| segR (by decide) r_47175_47206

end PackLean.D44.Dodindod.KC
