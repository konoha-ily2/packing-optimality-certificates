import PackLean.A9q.RootP
import PackLean.A9q.Main

/-!
# A9r: `IsMinEdge dod tet 2 s` for the root `s` of `P` in `[8.4777, 8.4778]`

`P` is the polynomial of degree 16 of Table 2 for dodintet (`RootP.P`).  `RootP.root_unique` says that its only
root in `[8.4777, 8.4778]` is `s√ = dodintet_s0`, and `A9q.Main.dodintet_n02_eq_proof` gives
`IsMinEdge dod tet 2 s√`.  Together: the equality of Theorem 2.3 for dodintet, with `s₀` defined as in the
paper (the root of `P` in the interval of Table 2), is proved in Lean.
-/

namespace PackLean.A9q.RootPMain
open PackLean.Formal PackLean.A9q.RootP

/-- **dodintet, with `s₀` the root of `P`**: the root of `P` in `[8.4777, 8.4778]` is the minimal edge
of a regular tetrahedron holding two unit-edge regular dodecahedra. -/
theorem dodintet_n02_eq_root {s : ℝ} (ha : 84777 / 10000 ≤ s) (hb : s ≤ 84778 / 10000) (hP : P s = 0) :
    IsMinEdge dod tet 2 s := by
  rw [root_unique ⟨ha, hb⟩ hP]
  exact PackLean.A9q.Main.dodintet_n02_eq_proof

/-- The same with the root given by `∃!`: `P` has exactly one root in `[8.4777, 8.4778]`, and it is the
minimal edge. -/
theorem dodintet_n02_eq_unique :
    ∃! s, s ∈ Set.Icc (84777 / 10000 : ℝ) (84778 / 10000) ∧ P s = 0 ∧ IsMinEdge dod tet 2 s := by
  obtain ⟨s, ⟨hs, hP⟩, hu⟩ := existsUnique_root
  exact ⟨s, ⟨hs, hP, dodintet_n02_eq_root hs.1 hs.2 hP⟩, fun t ht => hu t ⟨ht.1, ht.2.1⟩⟩

end PackLean.A9q.RootPMain

#assert_std_axioms PackLean.A9q.RootPMain.dodintet_n02_eq_root
#assert_std_axioms PackLean.A9q.RootPMain.dodintet_n02_eq_unique
