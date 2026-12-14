import PackLean.NS5L.Spec

/-!
# NS5L: claims for two antiprisms (cube container, stacked)

This file **only states claims** (proofs in `Ap4Main.lean`, `Ap5Main.lean`). It is separate from `Spec.lean` so that the trees
of the cases there need not be built again (as `SpecPr3.lean`). The value is `2h` (`h = antiH m` is the height of the antiprism with edge 1):
`antiH 4 = 2^(-1/4)` (`2h ≈ 1.6817928`), `antiH 5 = circR 5 = 1/(2 sin(π/5))` (`2h ≈ 1.7013016`).
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- Two regular square antiprisms (edge 1): the minimal edge of the cube is `2·antiH 4`. -/
def ap4incub_n02 : Prop := IsMinEdge (antiprism 4) cube 2 (2 * antiH 4)

/-- Two regular pentagonal antiprisms (edge 1): the minimal edge of the cube is `2·antiH 5`. -/
def ap5incub_n02 : Prop := IsMinEdge (antiprism 5) cube 2 (2 * antiH 5)

end PackLean.NS5L
