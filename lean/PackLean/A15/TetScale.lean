import PackLean.Formal.TetintCase
import PackLean.A15.ConstsX

/-!
# A15 stage 1: monotonicity in the scale, and the final restatement (N1, N7)

Design notes §1 item 1, §3.1, §7, §8 (`plan/A15_design.md`, authors' working notes).

* `low_cb`: `Low V nv cb p R κ` and `cb′ ≤ cb` ⇒ `Low V nv cb′ p R κ` (copy of `A9q/FarX.low_cb`, general in V and nv;
  types F and M use the left branch with μ ≥ 0, type S the right branch). Copied to avoid importing A9q.
* `isMinEdge_of_tetcert`: `TetCert VD 4 (s/2)` and `Fits tet tet 2 s` (0 ≤ s) ⇒ `IsMinEdge tet tet 2 s`
  (from `TetintCase.tet_lower_D`).
* `eq_of_cert` (N7): `TetCert VD 4 (s0X/2)` and `Fits tet tet 2 s0X` ⇒ the two statements of `SpecEqTet`.
  These two (far and local regions, and the upper-bound configuration) are the only remaining hypotheses.
-/

namespace PackLean.A15

open PackLean.Formal PackLean.Formal.PolyLP
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.TetSep (bT)
open PackLean.Formal.TetReduction (Low TetCert)
open PackLean.Formal.TetintFar (VD)

theorem dot_bT_sum (p : E3) : dot p (bT 0) + dot p (bT 1) + dot p (bT 2) + dot p (bT 3) = 0 := by
  simp [dot, bT, Fin.sum_univ_three]; ring

/-- **`Low` at `cb` gives `Low` at every `cb' ≤ cb`** (same as `A9q.FarX.low_cb`). -/
theorem low_cb {V : ℕ → E3} {nv : ℕ} {cb cb' : ℝ} (hc : cb' ≤ cb) {p : E3} {R : M3} {κ : ℝ}
    (h : Low V nv cb p R κ) : Low V nv cb' p R κ := by
  rcases h with ⟨μ, l0, hl0, lf, hlf, hμ, hκ⟩ | ⟨lf, hlf, hS⟩
  · have hμ0 : 0 ≤ μ := by
      have := dot_bT_sum p
      linarith [hμ 0, hμ 1, hμ 2, hμ 3]
    refine Or.inl ⟨μ, l0, hl0, lf, hlf, hμ, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hc hμ0]
  · exact Or.inr ⟨lf, hlf, by linarith⟩

/-- `TetCert` at `s/2` and a placement at `s` ⇒ `s` is the minimal edge. -/
theorem isMinEdge_of_tetcert {s : ℝ} (hs : 0 ≤ s) (hcert : TetCert VD 4 (s / 2))
    (hfit : Fits tet tet 2 s) : IsMinEdge tet tet 2 s :=
  ⟨⟨hs, hfit⟩, fun _ ⟨h0, hf⟩ => by
    have := TetintCase.tet_lower_D hcert h0 hf; linarith⟩

/-- **N7**: from the certificate and the configuration at s0X, the ∀ form and the ∃! form of `SpecEqTet`. -/
theorem eq_of_cert (hcert : TetCert VD 4 (s0X / 2)) (hfit : Fits tet tet 2 s0X) :
    tetintet_n02_eq_root ∧ tetintet_n02_eq_unique := by
  have hm : IsMinEdge tet tet 2 s0X := isMinEdge_of_tetcert s0X_pos.le hcert hfit
  refine ⟨fun s ha hb hP => ?_, ⟨s0X, ⟨s0X_mem, P_s0X, hm⟩, fun t ht => root_unique ht.1 ht.2.1⟩⟩
  rw [root_unique ⟨ha, hb⟩ hP]
  exact hm

end PackLean.A15
