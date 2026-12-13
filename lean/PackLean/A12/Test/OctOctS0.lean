import PackLean.A12.Test.OctOctMain
import PackLean.A12.Test.OctOctUp

/-!
# A14 (F9 + F10, 2026-12-07): **octinoct, `s* = s₀`** — one theorem

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the monic degree-20 `Pf`
(`f6_octinoct_poly` rescaled, `γ = lK · s₀`, `lK = 12`) in `[gl, gh] / 2^4000`: for two regular octahedra in
`s • oct` the minimal edge is `γ / lK` (`IsMinEdge`).  The lower bound and the equality from a feasible point are
`OctOctMain.octinoct_eq`; the feasible point at `σ s₀` is `OctOctUp.up_at`.
-/

namespace PackLean.A12.Test.OctOctS0

open PackLean.A12 PackLean.A12.Test.OctOctKD
open PackLean.Formal

theorem octinoct_s0 : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    IsMinEdge oct oct 2 (γ / lK) := by
  obtain ⟨γ, hγ, hf, _, heq⟩ := OctOctMain.octinoct_eq
  exact ⟨γ, hγ, hf, heq (OctOctUp.up_at hγ hf)⟩

#assert_std_axioms PackLean.A12.Test.OctOctS0.octinoct_s0

end PackLean.A12.Test.OctOctS0
