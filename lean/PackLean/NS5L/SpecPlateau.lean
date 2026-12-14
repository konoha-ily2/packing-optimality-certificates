import PackLean.NS5L.Spec

/-!
# NS5L: claims for the three plateau cases (claims only)

This file **only states claims** (`… : Prop` is not a proof; the proofs are in `PlateauMain.lean`).
In these cases the minimal edge for n = 2 is also the minimal edge for 3 pieces (and for 4).

* `pr5l3incub_n03`: for three regular pentagonal prisms (edge 1, height 3) the minimal edge of the cube is 3.
* `ap12incub_n03`, `ap12incub_n04`: for three and for four regular 12-gonal antiprisms (edge 1) the minimal edge of the cube is
  `2 · circR 12 · cos(π/24)` ≈ 3.8306488.
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

/-- Three regular pentagonal prisms (height 3): the minimal edge of the cube is 3. -/
def pr5l3incub_n03 : Prop := IsMinEdge (prism 5 3) cube 3 3

/-- Three regular 12-gonal antiprisms (edge 1): the minimal edge of the cube is `2 · circR 12 · cos(π/24)`. -/
def ap12incub_n03 : Prop := IsMinEdge (antiprism 12) cube 3 (2 * circR 12 * cos (π / 24))

/-- Four regular 12-gonal antiprisms (edge 1): the minimal edge of the cube is `2 · circR 12 · cos(π/24)`. -/
def ap12incub_n04 : Prop := IsMinEdge (antiprism 12) cube 4 (2 * circR 12 * cos (π / 24))

end

end PackLean.NS5L
