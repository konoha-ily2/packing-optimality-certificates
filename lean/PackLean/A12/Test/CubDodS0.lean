import PackLean.A12.Test.CubDodMain
import PackLean.A12.Test.CubDodUp

/-!
# A13 (F9 + F10, 2026-12-06): **cubindod, `s* = s₀`** — one theorem

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the degree-32 `f` (`f6_cubindod_minpoly`,
`Pf`) in `[gl, gh] / 2^4000`: for two cubes in `s • dod` the minimal edge is `γ` (`IsMinEdge`).  The lower bound and the
equality from a feasible point are `CubDodMain.cubindod_eq`; the feasible point at `σγ` is `CubDodUp.up_at`.
-/

namespace PackLean.A12.Test.CubDodS0

open PackLean.A12 PackLean.A12.Test.CubDodKD
open PackLean.Formal

theorem cubindod_s0 : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    IsMinEdge cube dod 2 γ := by
  obtain ⟨γ, hγ, hf, _, heq⟩ := CubDodMain.cubindod_eq
  exact ⟨γ, hγ, hf, heq (CubDodUp.up_at hγ hf)⟩

#assert_std_axioms PackLean.A12.Test.CubDodS0.cubindod_s0

end PackLean.A12.Test.CubDodS0
