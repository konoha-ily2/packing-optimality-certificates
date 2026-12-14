import PackLean.NS5L.Spec

/-!
# NS5L: claims for two cases with the axis along the cube (cube container; the cross-section decides)

This file **only states claims** (proofs in `Pr3l1Main.lean`, `Pr8l3Main.lean`). It is separate from `Spec.lean` so that the trees of the cases there
need not be built again (as `SpecAp.lean`, `SpecPr3.lean`). The values are those of the upper bounds in `pp/newsolids/opt2/` (`exact_upper_*.jsonl`).
`pr3incub` is the name in the catalogue's records (`L = 1`). The Lean names begin with `Pr3l1`, to distinguish them from pr3l3 (`Pr3…`).
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- Two triangular prisms (edge 1, height 1): the minimal edge of the cube is `√6/2` (≈ 1.2247449). -/
def pr3incub_n02 : Prop := IsMinEdge (prism 3 1) cube 2 (√6 / 2)

/-- Two octagonal prisms (edge 1, height 3): the minimal edge of the cube is `(4 + 3√2)/2` (≈ 4.1213203). -/
def pr8l3incub_n02 : Prop := IsMinEdge (prism 8 3) cube 2 ((4 + 3 * √2) / 2)

end PackLean.NS5L
