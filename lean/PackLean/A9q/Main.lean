import PackLean.A9q.EqOfCert
import PackLean.A9q.LocalXDone
import PackLean.A9q.BunX.All
import PackLean.E3i.NT.NTree

/-!
# A9q stage 5: **`dodintet_n02_eq`**, `IsMinEdge dod tet 2 s₀`

Design: `plan/A9q_dodintet_eq_design.md`.  The local part (`LocalXDone.hlocX`), the n-tree
(`E3i.NT.NTree.hn`) and the far records (`BunX.All.okAll`) are put into `EqOfCert.eq_of_local`.
-/

namespace PackLean.A9q.Main

/-- The minimal edge of the regular tetrahedron holding two unit-edge dodecahedra is exactly `s₀`. -/
theorem dodintet_n02_eq_proof : PackLean.Formal.dodintet_n02_eq :=
  PackLean.A9q.EqOfCert.eq_of_local PackLean.A9q.LocalXDone.hlocX
    PackLean.E3i.NT.NTree.hn PackLean.A9q.BunX.All.okAll

end PackLean.A9q.Main

#assert_std_axioms PackLean.A9q.Main.dodintet_n02_eq_proof
