import PackLean.NS5L.Spec

/-!
# NS5L: the form of the claim pr3l3incub_n02 (s* is stated as a root of P16 in an interval)

This file **only states a claim** (proof in `Pr3Main.lean`).
It is separate from `Spec.lean` so that the trees of the cases there need not be built again.

* `p3l3Poly s`: the integer polynomial of degree 16 of `pp/newsolids/opt2/README.md` (even in `s`;
  `POLY16` of `pr3l3_cert_ns5g.py`, coefficients from the highest degree down).
* Claim: there is a root `s` of `p3l3Poly` in `[267509/100000, 267510/100000]` such that the minimal edge of the cube for two triangular prisms
  (edge 1, height 3) is `s`. That `p3l3Poly` has only one real root in this interval is not part of this claim;
  it is proved in `Pr3Unique.lean` (`p3l3Poly_root_unique`).
* Check of the definition: the sign changes between the ends of the interval (`p3l3Poly_lo_neg`, `p3l3Poly_hi_pos`, by `norm_num`).
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- The polynomial of s* for pr3l3 (degree 16, integer coefficients). -/
def p3l3Poly (s : ℝ) : ℝ :=
  36922775409 * s ^ 16 - 1469419328832 * s ^ 14 + 24279313097620 * s ^ 12
    - 216509009778208 * s ^ 10 + 1134014707688278 * s ^ 8 - 3540332536407936 * s ^ 6
    + 6309122517499572 * s ^ 4 - 5684741710289568 * s ^ 2 + 1853020188851841

/-- Two triangular prisms (edge 1, height 3): the minimal edge of the cube is a root of `p3l3Poly` in
`[2.67509, 2.67510]` (≈ 2.6750939). -/
def pr3l3incub_n02 : Prop :=
  ∃ s : ℝ, 267509 / 100000 ≤ s ∧ s ≤ 267510 / 100000 ∧ p3l3Poly s = 0 ∧
    IsMinEdge (prism 3 3) cube 2 s

theorem p3l3Poly_lo_neg : p3l3Poly (267509 / 100000) < 0 := by norm_num [p3l3Poly]

theorem p3l3Poly_hi_pos : 0 < p3l3Poly (267510 / 100000) := by norm_num [p3l3Poly]

end PackLean.NS5L
