import PackLean.NS5L.Spec

/-!
# NS5L: the claim for a case whose minimal configurations move continuously (claim only)

This file **only states a claim** (`… : Prop` is not a proof; the proof is in `Pr5l3Main.lean`).

* `pr5l3incub_n02`: for two regular pentagonal prisms (edge 1, height 3) the minimal edge of the cube is 3 (the length fits exactly;
  in the minimal configurations the axis of a piece is parallel to an axis of the cube and the piece can turn freely about it).

The claim ap12incub_n02 (`2 circR 12 · cos(π/24)`) is in `SpecAp12.lean`.
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

/-- Two regular pentagonal prisms (height 3): the minimal edge of the cube is 3. -/
def pr5l3incub_n02 : Prop := IsMinEdge (prism 5 3) cube 2 3

end

end PackLean.NS5L
