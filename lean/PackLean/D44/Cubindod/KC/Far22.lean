-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f22 of the far segments 22 (v1.0.0 KR/Far22.lean), from the parts KR/Far22_q*.lean.
import PackLean.D44.Cubindod.KR.Far22_q0
import PackLean.D44.Cubindod.KR.Far22_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 19978 から歩 20876 まで（区間 30 本をつないだもの）。 -/
theorem f22 : (toks.drop 19978).foldl (wstepR P sbR) s_19978 = (toks.drop 20876).foldl (wstepR P sbR) s_20876 :=
  (segR (by decide) r_19978_20004).trans <| (segR (by decide) r_20004_20037).trans <| (segR (by decide) r_20037_20069).trans <| (segR (by decide) r_20069_20096).trans <| (segR (by decide) r_20096_20127).trans <| (segR (by decide) r_20127_20154).trans <| (segR (by decide) r_20154_20186).trans <| (segR (by decide) r_20186_20213).trans <| (segR (by decide) r_20213_20246).trans <| (segR (by decide) r_20246_20273).trans <| (segR (by decide) r_20273_20307).trans <| (segR (by decide) r_20307_20338).trans <| (segR (by decide) r_20338_20364).trans <| (segR (by decide) r_20364_20395).trans <| (segR (by decide) r_20395_20429).trans <| (segR (by decide) r_20429_20459).trans <| (segR (by decide) r_20459_20485).trans <| (segR (by decide) r_20485_20518).trans <| (segR (by decide) r_20518_20550).trans <| (segR (by decide) r_20550_20577).trans <| (segR (by decide) r_20577_20608).trans <| (segR (by decide) r_20608_20635).trans <| (segR (by decide) r_20635_20667).trans <| (segR (by decide) r_20667_20694).trans <| (segR (by decide) r_20694_20727).trans <| (segR (by decide) r_20727_20754).trans <| (segR (by decide) r_20754_20788).trans <| (segR (by decide) r_20788_20819).trans <| (segR (by decide) r_20819_20845).trans <| segR (by decide) r_20845_20876

end PackLean.D44.Cubindod.KC
