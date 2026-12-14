import PackLean.NS5L.Spec

/-!
# NS5L: the claim for pr6l3 (cube container; the cross-section decides)

This file **only states a claim** (proof in `Pr6l3Main.lean`). It is separate from `SpecS4.lean` so that the main theorems of pr3 and pr8l3
need not be built again. The value is that of the upper bound in `pp/newsolids/opt2/` (`exact_upper_*.jsonl`).
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- Two hexagonal prisms (edge 1, height 3): the minimal edge of the cube is `(√2 + 2√6)/2` (≈ 3.1565965). -/
def pr6l3incub_n02 : Prop := IsMinEdge (prism 6 3) cube 2 ((√2 + 2 * √6) / 2)

end PackLean.NS5L
