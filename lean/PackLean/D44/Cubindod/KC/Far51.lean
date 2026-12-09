-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f51 of the far segments 51 (v1.0.0 KR/Far51.lean), from the parts KR/Far51_q*.lean.
import PackLean.D44.Cubindod.KR.Far51_q0
import PackLean.D44.Cubindod.KR.Far51_q1

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 歩 46441 から歩 47346 まで（区間 30 本をつないだもの）。 -/
theorem f51 : (toks.drop 46441).foldl (wstepR P sbR) s_46441 = (toks.drop 47346).foldl (wstepR P sbR) s_47346 :=
  (segR (by decide) r_46441_46472).trans <| (segR (by decide) r_46472_46502).trans <| (segR (by decide) r_46502_46530).trans <| (segR (by decide) r_46530_46561).trans <| (segR (by decide) r_46561_46591).trans <| (segR (by decide) r_46591_46622).trans <| (segR (by decide) r_46622_46653).trans <| (segR (by decide) r_46653_46682).trans <| (segR (by decide) r_46682_46709).trans <| (segR (by decide) r_46709_46742).trans <| (segR (by decide) r_46742_46771).trans <| (segR (by decide) r_46771_46800).trans <| (segR (by decide) r_46800_46830).trans <| (segR (by decide) r_46830_46862).trans <| (segR (by decide) r_46862_46894).trans <| (segR (by decide) r_46894_46925).trans <| (segR (by decide) r_46925_46951).trans <| (segR (by decide) r_46951_46983).trans <| (segR (by decide) r_46983_47014).trans <| (segR (by decide) r_47014_47042).trans <| (segR (by decide) r_47042_47069).trans <| (segR (by decide) r_47069_47099).trans <| (segR (by decide) r_47099_47130).trans <| (segR (by decide) r_47130_47164).trans <| (segR (by decide) r_47164_47196).trans <| (segR (by decide) r_47196_47222).trans <| (segR (by decide) r_47222_47252).trans <| (segR (by decide) r_47252_47286).trans <| (segR (by decide) r_47286_47316).trans <| segR (by decide) r_47316_47346

end PackLean.D44.Cubindod.KC
