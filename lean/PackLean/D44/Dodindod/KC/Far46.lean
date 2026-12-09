-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f46 of the far segments 46 (v1.0.0 KR/Far46.lean), from the parts KR/Far46_q*.lean.
import PackLean.D44.Dodindod.KR.Far46_q0
import PackLean.D44.Dodindod.KR.Far46_q1

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 歩 43609 から歩 44510 まで（区間 30 本をつないだもの）。 -/
theorem f46 : (toks.drop 43609).foldl (wstepR P sbR) s_43609 = (toks.drop 44510).foldl (wstepR P sbR) s_44510 :=
  (segR (by decide) r_43609_43637).trans <| (segR (by decide) r_43637_43669).trans <| (segR (by decide) r_43669_43698).trans <| (segR (by decide) r_43698_43726).trans <| (segR (by decide) r_43726_43760).trans <| (segR (by decide) r_43760_43790).trans <| (segR (by decide) r_43790_43819).trans <| (segR (by decide) r_43819_43852).trans <| (segR (by decide) r_43852_43876).trans <| (segR (by decide) r_43876_43909).trans <| (segR (by decide) r_43909_43937).trans <| (segR (by decide) r_43937_43970).trans <| (segR (by decide) r_43970_43998).trans <| (segR (by decide) r_43998_44027).trans <| (segR (by decide) r_44027_44058).trans <| (segR (by decide) r_44058_44088).trans <| (segR (by decide) r_44088_44119).trans <| (segR (by decide) r_44119_44148).trans <| (segR (by decide) r_44148_44177).trans <| (segR (by decide) r_44177_44208).trans <| (segR (by decide) r_44208_44240).trans <| (segR (by decide) r_44240_44270).trans <| (segR (by decide) r_44270_44299).trans <| (segR (by decide) r_44299_44326).trans <| (segR (by decide) r_44326_44357).trans <| (segR (by decide) r_44357_44386).trans <| (segR (by decide) r_44386_44421).trans <| (segR (by decide) r_44421_44450).trans <| (segR (by decide) r_44450_44479).trans <| segR (by decide) r_44479_44510

end PackLean.D44.Dodindod.KC
