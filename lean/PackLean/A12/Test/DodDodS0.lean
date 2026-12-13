import PackLean.A12.Test.DodDodMain
import PackLean.A12.Test.DodDodUp

/-!
# A14 stage 2 (2026-12-07): **dodindod, `s* = s₀`** — one theorem

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the monic degree-28 `Pf`
(`f6_dodindod_poly` rescaled, `γ = lK · s₀`, `lK = 56110`) in `[gl, gh] / 2^4000`: for two regular dodecahedra in
`s • dod` the minimal edge is `γ / lK` (`IsMinEdge`).  The lower bound and the equality from a feasible point are
`DodDodMain.dodindod_eq`; the feasible point at `σ s₀` is `DodDodUp.up_at`.
-/

namespace PackLean.A12.Test.DodDodS0

open PackLean.A12 PackLean.A12.Test.DodDodKD
open PackLean.Formal

theorem dodindod_s0 : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    IsMinEdge dod dod 2 (γ / lK) := by
  obtain ⟨γ, hγ, hf, _, heq⟩ := DodDodMain.dodindod_eq
  exact ⟨γ, hγ, hf, heq (DodDodUp.up_at hγ hf)⟩

#assert_std_axioms PackLean.A12.Test.DodDodS0.dodindod_s0

end PackLean.A12.Test.DodDodS0
