import PackLean.Formal.Spec

/-!
# The equality claim for `dodintet_n02` (A9q)

`Spec.lean` states `dodintet_n02` as `EdgeBetween dod tet 2 a b` (a bracket of width `2√2 · 2·10⁻¹⁰`).
This file adds, without changing `Spec.lean`, the stronger claim that the minimal edge is exactly
`s₀`, a number given by nested square roots (the form of PR #163, `review/150/dodintet_radicals.py`):

  `s₀ = (√2/4) · (a + t₁√c₁ − t₂√c₂ − t₃√c₃)`,
  `c₁ = 3(13 + √5)/2`, `c₂ = (35 + 9√5)/2`, `c₃ = (15 + 3√5)/2` (`c₂ = c₁c₃/9`),

with `a, t₁, t₂, t₃ ∈ ℚ(√5)` as below; `s₀ = 8.47778973610387924805…`.

By `IsMinEdge.mem_of_edgeBetween`, the claim is consistent with `dodintet_n02`
(`s₀` lies in its bracket).  The proof is `PackLean.A9q.Main.dodintet_n02_eq_proof` (A9q, not part of the build of `Spec.lean`).
-/

namespace PackLean.Formal

/-- `s₀`, the minimal edge of a regular tetrahedron holding two unit-edge regular dodecahedra. -/
noncomputable def dodintet_s0 : ℝ :=
  let r5 := √5
  let a := 55247105 / 8961058 + 11907671 / 4480529 * r5
  let t1 := (48351675 + 21592475 * r5) / 17922116
  let t2 := 20942793 / 17922116 + 54619007 / 89610580 * r5
  let t3 := 3949581 / 17922116 - 1345863 / 89610580 * r5
  √2 / 4 * (a + t1 * √(3 * (13 + r5) / 2) - t2 * √((35 + 9 * r5) / 2) - t3 * √((15 + 3 * r5) / 2))

/-- **dodintet_n02, exactly**: the minimal edge is `s₀`. -/
def dodintet_n02_eq : Prop := IsMinEdge dod tet 2 dodintet_s0

end PackLean.Formal
