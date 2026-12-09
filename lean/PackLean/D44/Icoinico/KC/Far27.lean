-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f27 of the far segments 27 (v1.0.0 KR/Far27.lean), from the parts KR/Far27_q*.lean.
import PackLean.D44.Icoinico.KR.Far27_q0
import PackLean.D44.Icoinico.KR.Far27_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 24505 から歩 25405 まで（区間 30 本をつないだもの）。 -/
theorem f27 : (toks.drop 24505).foldl (wstepR P sbR) s_24505 = (toks.drop 25405).foldl (wstepR P sbR) s_25405 :=
  (segR (by decide) r_24505_24536).trans <| (segR (by decide) r_24536_24564).trans <| (segR (by decide) r_24564_24594).trans <| (segR (by decide) r_24594_24622).trans <| (segR (by decide) r_24622_24651).trans <| (segR (by decide) r_24651_24686).trans <| (segR (by decide) r_24686_24717).trans <| (segR (by decide) r_24717_24746).trans <| (segR (by decide) r_24746_24773).trans <| (segR (by decide) r_24773_24806).trans <| (segR (by decide) r_24806_24837).trans <| (segR (by decide) r_24837_24864).trans <| (segR (by decide) r_24864_24896).trans <| (segR (by decide) r_24896_24925).trans <| (segR (by decide) r_24925_24953).trans <| (segR (by decide) r_24953_24984).trans <| (segR (by decide) r_24984_25015).trans <| (segR (by decide) r_25015_25042).trans <| (segR (by decide) r_25042_25076).trans <| (segR (by decide) r_25076_25109).trans <| (segR (by decide) r_25109_25136).trans <| (segR (by decide) r_25136_25165).trans <| (segR (by decide) r_25165_25196).trans <| (segR (by decide) r_25196_25227).trans <| (segR (by decide) r_25227_25254).trans <| (segR (by decide) r_25254_25287).trans <| (segR (by decide) r_25287_25315).trans <| (segR (by decide) r_25315_25342).trans <| (segR (by decide) r_25342_25376).trans <| segR (by decide) r_25376_25405

end PackLean.D44.Icoinico.KC
