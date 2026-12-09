import PackLean.Formal.Spec

/-!
# The equality claim for `tetintet_n02` (A15)

`Spec.lean` states `tetintet_n02` as `EdgeBetween tet tet 2 a b` (a bracket of width `2·10⁻¹⁰`).
This file adds, without changing `Spec.lean`, the stronger claim that the minimal edge is exactly the
root `s₀ ≈ 1.95356424456158` of the quintic of Table 2 of the paper (`p1.tex`, `tab:algebraic`):

  `P(s) = 576s⁵ − 2112s⁴ + 2528s³ − 1296s² + 231s + 19`, `1.9535 ≤ s₀ ≤ 1.9536`.

Three forms: as for `dodintet` (`A9q/RootPMain.lean`), every root of `P` in the interval is the minimal
edge (`tetintet_n02_eq_root`), and there is exactly one such root and it is the minimal edge
(`tetintet_n02_eq_unique`); and the two in one statement (`tetintet_n02_eq_one`: `P` has a root `s` in the
interval, it is the only root there, and `s` is the minimal edge).  These are statements only
(`def … : Prop`); they are proved in `A15/Main.lean` (`PackLean.A15.tetintet_n02_eq`,
`PackLean.A15.tetintet_n02_eq_one`), which is not part of the build of `Spec.lean`.

Not stated here: the case with reflections allowed, the uniqueness of the optimal configuration, and
the irreducibility of `P` or which of its real roots `s₀` is.
-/

namespace PackLean.Formal

/-- The quintic of Table 2 for `tetintet`. -/
def tetintetP (s : ℝ) : ℝ := 576 * s ^ 5 - 2112 * s ^ 4 + 2528 * s ^ 3 - 1296 * s ^ 2 + 231 * s + 19

/-- **tetintet_n02, exactly** (∀ form): every root of `P` in `[1.9535, 1.9536]` is the minimal edge of a
regular tetrahedron holding two unit-edge regular tetrahedra. -/
def tetintet_n02_eq_root : Prop :=
  ∀ s : ℝ, 19535 / 10000 ≤ s → s ≤ 19536 / 10000 → tetintetP s = 0 → IsMinEdge tet tet 2 s

/-- **tetintet_n02, exactly** (∃! form): `P` has exactly one root in `[1.9535, 1.9536]`, and it is the
minimal edge. -/
def tetintet_n02_eq_unique : Prop :=
  ∃! s : ℝ, s ∈ Set.Icc (19535 / 10000 : ℝ) (19536 / 10000) ∧ tetintetP s = 0 ∧ IsMinEdge tet tet 2 s

/-- **tetintet_n02, exactly** (one statement): `P` has a root `s` in `[1.9535, 1.9536]`, it is the only
root of `P` there, and `s` is the minimal edge. -/
def tetintet_n02_eq_one : Prop :=
  ∃ s ∈ Set.Icc (19535 / 10000 : ℝ) (19536 / 10000),
    tetintetP s = 0 ∧ IsMinEdge tet tet 2 s ∧
      ∀ t ∈ Set.Icc (19535 / 10000 : ℝ) (19536 / 10000), tetintetP t = 0 → t = s

end PackLean.Formal
