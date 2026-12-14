import PackLean.NS5L.Spec

/-!
# NS5L: the claim ap12incub_n02 (cube container)

This file **only states a claim** (proof in `Ap12Main.lean`). The value is the minimal width of the regular 24-gon seen from above,
`2 R cos(π/24)` (`R = circR 12`) ≈ 3.8306488. The formula is that of ap6 and ap8 (`SpecApW.lean`), but a single ap12
fits in a smaller cube (with its axis tilted towards a diagonal), so the lower bound is of the form "two do not fit" (centre lemma).
-/

namespace PackLean.NS5L

open Real PackLean.Formal

/-- Two regular 12-gonal antiprisms (edge 1): the minimal edge of the cube is `2 · circR 12 · cos(π/24)`. -/
def ap12incub_n02 : Prop := IsMinEdge (antiprism 12) cube 2 (2 * circR 12 * cos (π / 24))

end PackLean.NS5L
