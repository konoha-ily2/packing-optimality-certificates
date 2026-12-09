-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f65 of the far segments 65 (v1.0.0 KR/Far65.lean), from the parts KR/Far65_q*.lean.
import PackLean.D44.Icoinico.KR.Far65_q0
import PackLean.D44.Icoinico.KR.Far65_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 59423 から歩 60321 まで（区間 30 本をつないだもの）。 -/
theorem f65 : (toks.drop 59423).foldl (wstepR P sbR) s_59423 = (toks.drop 60321).foldl (wstepR P sbR) s_60321 :=
  (segR (by decide) r_59423_59453).trans <| (segR (by decide) r_59453_59482).trans <| (segR (by decide) r_59482_59512).trans <| (segR (by decide) r_59512_59541).trans <| (segR (by decide) r_59541_59572).trans <| (segR (by decide) r_59572_59602).trans <| (segR (by decide) r_59602_59630).trans <| (segR (by decide) r_59630_59662).trans <| (segR (by decide) r_59662_59689).trans <| (segR (by decide) r_59689_59721).trans <| (segR (by decide) r_59721_59750).trans <| (segR (by decide) r_59750_59785).trans <| (segR (by decide) r_59785_59816).trans <| (segR (by decide) r_59816_59843).trans <| (segR (by decide) r_59843_59875).trans <| (segR (by decide) r_59875_59902).trans <| (segR (by decide) r_59902_59932).trans <| (segR (by decide) r_59932_59964).trans <| (segR (by decide) r_59964_59993).trans <| (segR (by decide) r_59993_60025).trans <| (segR (by decide) r_60025_60053).trans <| (segR (by decide) r_60053_60082).trans <| (segR (by decide) r_60082_60115).trans <| (segR (by decide) r_60115_60145).trans <| (segR (by decide) r_60145_60175).trans <| (segR (by decide) r_60175_60205).trans <| (segR (by decide) r_60205_60235).trans <| (segR (by decide) r_60235_60262).trans <| (segR (by decide) r_60262_60293).trans <| segR (by decide) r_60293_60321

end PackLean.D44.Icoinico.KC
