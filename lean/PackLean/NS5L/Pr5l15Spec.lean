import PackLean.NS5L.Spec

/-!
# NS5L: the claim for pr5l15 (cube container; the cross-section decides)

This file **only states a claim** (proof in `Pr5l15Main.lean`). The value is that of the upper bound in `pp/newsolids/opt2/` (`exact_upper_*.jsonl`).
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- Two pentagonal prisms (edge 1, height 3/2): the minimal edge of the cube is `(√(650 + 290√5) − 15 − 5√5)/4` (≈ 2.4634517). -/
def pr5l15incub_n02 : Prop := IsMinEdge (prism 5 (3 / 2)) cube 2 ((√(650 + 290 * √5) - 15 - 5 * √5) / 4)

end PackLean.NS5L
