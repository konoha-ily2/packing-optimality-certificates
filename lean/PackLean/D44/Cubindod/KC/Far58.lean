-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f58 of the far segments 58 (v1.0.0 KR/Far58.lean), from the parts KR/Far58_q*.lean.
import PackLean.D44.Cubindod.KR.Far58_q0
import PackLean.D44.Cubindod.KR.Far58_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 52755 から歩 53657 まで（区間 30 本をつないだもの）。 -/
theorem f58 : (toks.drop 52755).foldl (wstepR P sbR) s_52755 = (toks.drop 53657).foldl (wstepR P sbR) s_53657 :=
  (segR (by decide) r_52755_52784).trans <| (segR (by decide) r_52784_52816).trans <| (segR (by decide) r_52816_52847).trans <| (segR (by decide) r_52847_52878).trans <| (segR (by decide) r_52878_52905).trans <| (segR (by decide) r_52905_52937).trans <| (segR (by decide) r_52937_52969).trans <| (segR (by decide) r_52969_52994).trans <| (segR (by decide) r_52994_53027).trans <| (segR (by decide) r_53027_53053).trans <| (segR (by decide) r_53053_53083).trans <| (segR (by decide) r_53083_53117).trans <| (segR (by decide) r_53117_53147).trans <| (segR (by decide) r_53147_53179).trans <| (segR (by decide) r_53179_53206).trans <| (segR (by decide) r_53206_53239).trans <| (segR (by decide) r_53239_53269).trans <| (segR (by decide) r_53269_53297).trans <| (segR (by decide) r_53297_53327).trans <| (segR (by decide) r_53327_53359).trans <| (segR (by decide) r_53359_53389).trans <| (segR (by decide) r_53389_53417).trans <| (segR (by decide) r_53417_53451).trans <| (segR (by decide) r_53451_53477).trans <| (segR (by decide) r_53477_53506).trans <| (segR (by decide) r_53506_53540).trans <| (segR (by decide) r_53540_53567).trans <| (segR (by decide) r_53567_53596).trans <| (segR (by decide) r_53596_53627).trans <| segR (by decide) r_53627_53657

end PackLean.D44.Cubindod.KC
