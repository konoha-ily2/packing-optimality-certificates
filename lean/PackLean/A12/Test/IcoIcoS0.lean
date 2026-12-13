import PackLean.A12.Test.IcoIcoMain
import PackLean.A12.Test.IcoIcoUp

/-!
# A14 stage 3 (2026-12-08): **icoinico, `s* = s₀`** — one theorem

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the monic degree-48 `Pf`
(`f6_icoinico_poly` rescaled, `γ = lK · s₀`, `lK = 2437548`) in `[gl, gh] / 2^4000`: for two regular icosahedra in
`s • ico` the minimal edge is `γ / lK` (`IsMinEdge`).  The lower bound and the equality from a feasible point are
`IcoIcoMain.icoinico_eq`; the feasible point at `σ s₀` is `IcoIcoUp.up_at`.
-/

namespace PackLean.A12.Test.IcoIcoS0

open PackLean.A12 PackLean.A12.Test.IcoIcoKD
open PackLean.Formal

theorem icoinico_s0 : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    IsMinEdge ico ico 2 (γ / lK) := by
  obtain ⟨γ, hγ, hf, _, heq⟩ := IcoIcoMain.icoinico_eq
  exact ⟨γ, hγ, hf, heq (IcoIcoUp.up_at hγ hf)⟩

#assert_std_axioms PackLean.A12.Test.IcoIcoS0.icoinico_s0

end PackLean.A12.Test.IcoIcoS0
