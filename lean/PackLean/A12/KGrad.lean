import PackLean.A12.KTab
import PackLean.A12.NearS2

/-!
# A12f stage 4 (15.4.3): gradZero from the shared table of products (`KGrad`)

Design: `plan/A12f_design.md` §15.4.3, §16.4 (remark 7: the candidates are summed with their weights as values in
`K`, the partial derivative `pder` is taken of each candidate's polynomial, not of a summed polynomial).

For a W group `[(c_k, F_k, G_k)]` and an axis `i`, `gsumT` evaluates `Σ_k c_k (s₂ · tEval (∂_i F_k) − S₀' · tEval (∂_i G_k))`
with the table of `KTab` (the same rows as eZero: `pder` only lowers degrees) and `gradZeroT` asks `zK` of it.

**`gradZeroT_spec`**: if it is zero, then `Σ_k c_k (∂_i F_k(p*) − S₀ ∂_i G_k(p*)) = 0` with `p* = U / W` — the form of
the hypothesis `hgz` of `NearS.nearS2_main`.
-/

namespace PackLean.A12.KGrad

open PackLean.D28 (FE fadd fsmul Mono Poly nth)
open PackLean.A9q.PolySemT (CSem)
open PackLean.Formal.FieldSem (fval Len)
open PackLean.Formal.PolySemG (pEval)
open PackLean.A12.KTab (TRow headOk rowsOk tEval tEval_val)
open PackLean.A12.NearS (pder)

/-- `Σ_k c_k (s₂ · tEval (∂_i F_k) − S₀' · tEval (∂_i G_k))`. -/
def gsumT (mul : FE → FE → FE) (zero : FE) (tab : List TRow) (k : Int) (d : Nat) (s2 : Int) (s0 : FE) (i : Nat) :
    List (Int × Poly × Poly) → Option FE
  | [] => some zero
  | x :: rest =>
    match tEval zero tab k d (pder i x.2.1), tEval zero tab k d (pder i x.2.2),
      gsumT mul zero tab k d s2 s0 i rest with
    | some f, some g, some z => some (fadd z (fsmul x.1 (fadd (fsmul s2 f) (fsmul (-1) (mul s0 g)))))
    | _, _, _ => none

/-- The zero test of gradZero on axis `i` for one W group. -/
def gradZeroT (mul : FE → FE → FE) (zK : FE → Bool) (zero : FE) (tab : List TRow) (k : Int) (d : Nat) (s2 : Int)
    (s0 : FE) (i : Nat) (fs : List (Int × Poly × Poly)) : Bool :=
  match gsumT mul zero tab k d s2 s0 i fs with
  | some z => zK z
  | none => false

/-- `pder` keeps the shape (three exponents, the length of the coefficients). -/
theorem pder_WF {ps : List ℕ} (i : ℕ) : ∀ {p : Poly}, PackLean.Formal.PolySemG.WF ps p →
    PackLean.Formal.PolySemG.WF ps (pder i p) := by
  intro p
  induction p with
  | nil => intro _; simp [pder, PackLean.Formal.PolySemG.WF]
  | cons e p ih =>
    intro hp
    rw [PackLean.Formal.PolySemG.WF_cons] at hp
    have ih' := ih hp.2
    unfold pder at ih' ⊢
    rw [List.filterMap_cons]
    by_cases h : nth e.1 i 0 = 0
    · simp only [h, beq_self_eq_true, ↓reduceIte]; exact ih'
    · have hb : (nth e.1 i 0 == 0) = false := by simpa using h
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte, PackLean.Formal.PolySemG.WF_cons]
      exact ⟨⟨by rw [List.length_set]; exact hp.1.1, PackLean.Formal.FieldSem.len_fsmul _ hp.1.2⟩, ih'⟩

noncomputable section

variable {S : CSem}

theorem gsumT_val {one : FE} (hone : S.good one) (hone1 : S.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g) (hlen : gens.length = 5)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk S.mul gens tab 1 (tab.length - 1) = true)
    {k : ℤ} {p : ℕ} (ha4 : a 4 = k * √(p : ℝ)) (ha3 : a 3 ≠ 0) {d : ℕ}
    {s2 : ℤ} {s0 : FE} (hs0 : S.good s0) {S0 : ℝ} (hS0 : S.val s0 = s2 * S0) (i : ℕ) :
    ∀ (fs : List (Int × Poly × Poly)), (∀ x ∈ fs, PackLean.Formal.PolySemG.WF [p] x.2.1 ∧
        PackLean.Formal.PolySemG.WF [p] x.2.2) → ∀ {z : FE}, gsumT S.mul S.zero tab k d s2 s0 i fs = some z →
      S.good z ∧ S.val z = s2 * k * a 3 ^ d * (fs.map (fun x => (x.1 : ℝ) *
        (pEval [p] (pder i x.2.1) (fun j => a j.val / a 3) - S0 * pEval [p] (pder i x.2.2) (fun j => a j.val / a 3)))).sum := by
  intro fs
  induction fs with
  | nil => intro _ z hz; simp only [gsumT, Option.some.injEq] at hz; subst hz; simp [S.good_zero, S.val_zero]
  | cons x fs ih =>
    intro hw z hz
    have hx := hw x (by simp)
    have hw' : ∀ y ∈ fs, _ := fun y hy => hw y (by simp [hy])
    simp only [gsumT] at hz
    split at hz
    · rename_i f g z' h0 h1 h2
      simp only [Option.some.injEq] at hz
      subst hz
      obtain ⟨gf, vf⟩ := tEval_val hone hone1 hg hlen hh hr ha4 ha3 _ (pder_WF i hx.1) h0
      obtain ⟨gG, vG⟩ := tEval_val hone hone1 hg hlen hh hr ha4 ha3 _ (pder_WF i hx.2) h1
      obtain ⟨gz, vz⟩ := ih hw' h2
      have g1 := S.good_smul s2 gf
      have g2 := S.good_smul (-1) (S.good_mul hs0 gG)
      have g3 := S.good_smul x.1 (S.good_add g1 g2)
      refine ⟨S.good_add gz g3, ?_⟩
      rw [S.val_add gz g3, S.val_smul, S.val_add g1 g2, S.val_smul, S.val_smul, S.val_mul hs0 gG, vf, vG, vz, hS0,
        List.map_cons, List.sum_cons]
      push_cast
      ring
    · simp at hz

/-- **gradZero from the zero test of the table**: `Σ_k c_k (∂_i F_k(p*) − S₀ ∂_i G_k(p*)) = 0`. -/
theorem gradZeroT_spec {one : FE} (hone : S.good one) (hone1 : S.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g) (hlen : gens.length = 5)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk S.mul gens tab 1 (tab.length - 1) = true)
    {k : ℤ} (hk : k ≠ 0) {p : ℕ} (ha4 : a 4 = k * √(p : ℝ)) (ha3 : a 3 ≠ 0) {d : ℕ}
    {zK : FE → Bool} (hz : ∀ {x}, S.good x → zK x = true → S.val x = 0)
    {s2 : ℤ} (hs2 : s2 ≠ 0) {s0 : FE} (hs0 : S.good s0) {S0 : ℝ} (hS0 : S.val s0 = s2 * S0) (i : ℕ)
    {fs : List (Int × Poly × Poly)}
    (hw : ∀ x ∈ fs, PackLean.Formal.PolySemG.WF [p] x.2.1 ∧ PackLean.Formal.PolySemG.WF [p] x.2.2)
    (h : gradZeroT S.mul zK S.zero tab k d s2 s0 i fs = true) :
    (fs.map (fun x => (x.1 : ℝ) * (pEval [p] (pder i x.2.1) (fun j => a j.val / a 3) -
      S0 * pEval [p] (pder i x.2.2) (fun j => a j.val / a 3)))).sum = 0 := by
  unfold gradZeroT at h
  split at h
  · rename_i z hz'
    obtain ⟨gz, vz⟩ := gsumT_val hone hone1 hg hlen hh hr ha4 ha3 hs0 hS0 i fs hw hz'
    have h0 := hz gz h
    rw [vz] at h0
    have hne : (s2 : ℝ) * k * a 3 ^ d ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast hs2) (by exact_mod_cast hk)) (pow_ne_zero _ ha3)
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 hne
    · exact h1
  · simp at h

end

#assert_std_axioms PackLean.A12.KGrad.gsumT_val PackLean.A12.KGrad.gradZeroT_spec

end PackLean.A12.KGrad
