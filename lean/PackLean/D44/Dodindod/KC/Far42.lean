-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f42 of the far segments 42 (v1.0.0 KR/Far42.lean), from the parts KR/Far42_q*.lean.
import PackLean.D44.Dodindod.KR.Far42_q0
import PackLean.D44.Dodindod.KR.Far42_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 40007 から歩 40906 まで（区間 30 本をつないだもの）。 -/
theorem f42 : (toks.drop 40007).foldl (wstepR P sbR) s_40007 = (toks.drop 40906).foldl (wstepR P sbR) s_40906 :=
  (segR (by decide) r_40007_40037).trans <| (segR (by decide) r_40037_40067).trans <| (segR (by decide) r_40067_40097).trans <| (segR (by decide) r_40097_40127).trans <| (segR (by decide) r_40127_40158).trans <| (segR (by decide) r_40158_40185).trans <| (segR (by decide) r_40185_40217).trans <| (segR (by decide) r_40217_40247).trans <| (segR (by decide) r_40247_40278).trans <| (segR (by decide) r_40278_40306).trans <| (segR (by decide) r_40306_40337).trans <| (segR (by decide) r_40337_40367).trans <| (segR (by decide) r_40367_40398).trans <| (segR (by decide) r_40398_40427).trans <| (segR (by decide) r_40427_40453).trans <| (segR (by decide) r_40453_40486).trans <| (segR (by decide) r_40486_40515).trans <| (segR (by decide) r_40515_40545).trans <| (segR (by decide) r_40545_40575).trans <| (segR (by decide) r_40575_40604).trans <| (segR (by decide) r_40604_40636).trans <| (segR (by decide) r_40636_40666).trans <| (segR (by decide) r_40666_40695).trans <| (segR (by decide) r_40695_40727).trans <| (segR (by decide) r_40727_40755).trans <| (segR (by decide) r_40755_40783).trans <| (segR (by decide) r_40783_40816).trans <| (segR (by decide) r_40816_40847).trans <| (segR (by decide) r_40847_40876).trans <| segR (by decide) r_40876_40906

end PackLean.D44.Dodindod.KC
