import PackLean.NS5L.Spec

/-!
# NS5L: claims for two antiprisms whose minimal edge is a width (cube container)

This file **only states claims** (proofs in `Ap6Main.lean`, `Ap8Main.lean`). It is separate from `Spec.lean` so that the trees of the cases there
need not be built again (as `SpecAp.lean`). The value is the minimal width of the regular `2m`-gon seen from above,
`2 R cos(π/2m)` (`R = circR m`): for ap6, `R = 1` gives `2 cos(π/12) = (√2 + √6)/2 ≈ 1.9318517`;
for ap8 it is `2 · circR 8 · cos(π/16) ≈ 2.5629154`.
-/

namespace PackLean.NS5L

open Real PackLean.Formal

/-- Two regular hexagonal antiprisms (edge 1): the minimal edge of the cube is `(√2 + √6)/2`. -/
def ap6incub_n02 : Prop := IsMinEdge (antiprism 6) cube 2 ((√2 + √6) / 2)

/-- Two regular octagonal antiprisms (edge 1): the minimal edge of the cube is `2 · circR 8 · cos(π/16)`. -/
def ap8incub_n02 : Prop := IsMinEdge (antiprism 8) cube 2 (2 * circR 8 * cos (π / 16))

end PackLean.NS5L
