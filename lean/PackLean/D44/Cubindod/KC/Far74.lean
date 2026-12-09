-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f74 of the far segments 74 (v1.0.0 KR/Far74.lean), from the parts KR/Far74_q*.lean.
import PackLean.D44.Cubindod.KR.Far74_q0
import PackLean.D44.Cubindod.KR.Far74_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 67164 から歩 68061 まで（区間 30 本をつないだもの）。 -/
theorem f74 : (toks.drop 67164).foldl (wstepR P sbR) s_67164 = (toks.drop 68061).foldl (wstepR P sbR) s_68061 :=
  (segR (by decide) r_67164_67190).trans <| (segR (by decide) r_67190_67226).trans <| (segR (by decide) r_67226_67252).trans <| (segR (by decide) r_67252_67285).trans <| (segR (by decide) r_67285_67315).trans <| (segR (by decide) r_67315_67344).trans <| (segR (by decide) r_67344_67372).trans <| (segR (by decide) r_67372_67401).trans <| (segR (by decide) r_67401_67428).trans <| (segR (by decide) r_67428_67463).trans <| (segR (by decide) r_67463_67491).trans <| (segR (by decide) r_67491_67521).trans <| (segR (by decide) r_67521_67548).trans <| (segR (by decide) r_67548_67584).trans <| (segR (by decide) r_67584_67617).trans <| (segR (by decide) r_67617_67643).trans <| (segR (by decide) r_67643_67674).trans <| (segR (by decide) r_67674_67702).trans <| (segR (by decide) r_67702_67731).trans <| (segR (by decide) r_67731_67762).trans <| (segR (by decide) r_67762_67794).trans <| (segR (by decide) r_67794_67819).trans <| (segR (by decide) r_67819_67853).trans <| (segR (by decide) r_67853_67882).trans <| (segR (by decide) r_67882_67911).trans <| (segR (by decide) r_67911_67938).trans <| (segR (by decide) r_67938_67969).trans <| (segR (by decide) r_67969_68003).trans <| (segR (by decide) r_68003_68034).trans <| segR (by decide) r_68034_68061

end PackLean.D44.Cubindod.KC
