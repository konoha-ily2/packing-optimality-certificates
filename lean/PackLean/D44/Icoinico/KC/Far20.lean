-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- The chain f20 of the far segments 20 (v1.0.0 KR/Far20.lean), from the parts KR/Far20_q*.lean.
import PackLean.D44.Icoinico.KR.Far20_q0
import PackLean.D44.Icoinico.KR.Far20_q1

namespace PackLean.D44.Icoinico.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Icoinico PackLean.D44.Icoinico.K PackLean.D44.Icoinico.KR

set_option maxRecDepth 100000 in
/-- 歩 18207 から歩 19105 まで（区間 30 本をつないだもの）。 -/
theorem f20 : (toks.drop 18207).foldl (wstepR P sbR) s_18207 = (toks.drop 19105).foldl (wstepR P sbR) s_19105 :=
  (segR (by decide) r_18207_18236).trans <| (segR (by decide) r_18236_18266).trans <| (segR (by decide) r_18266_18294).trans <| (segR (by decide) r_18294_18328).trans <| (segR (by decide) r_18328_18355).trans <| (segR (by decide) r_18355_18386).trans <| (segR (by decide) r_18386_18415).trans <| (segR (by decide) r_18415_18446).trans <| (segR (by decide) r_18446_18475).trans <| (segR (by decide) r_18475_18504).trans <| (segR (by decide) r_18504_18535).trans <| (segR (by decide) r_18535_18565).trans <| (segR (by decide) r_18565_18593).trans <| (segR (by decide) r_18593_18627).trans <| (segR (by decide) r_18627_18655).trans <| (segR (by decide) r_18655_18686).trans <| (segR (by decide) r_18686_18715).trans <| (segR (by decide) r_18715_18746).trans <| (segR (by decide) r_18746_18775).trans <| (segR (by decide) r_18775_18802).trans <| (segR (by decide) r_18802_18835).trans <| (segR (by decide) r_18835_18862).trans <| (segR (by decide) r_18862_18894).trans <| (segR (by decide) r_18894_18922).trans <| (segR (by decide) r_18922_18951).trans <| (segR (by decide) r_18951_18985).trans <| (segR (by decide) r_18985_19012).trans <| (segR (by decide) r_19012_19046).trans <| (segR (by decide) r_19046_19075).trans <| segR (by decide) r_19075_19105

end PackLean.D44.Icoinico.KC
