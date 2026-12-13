import PackLean.A12.QExt

/-!
# A14: `L = K[√D]` over `K = ℤ[γ]/(f)` with computable operations (`LS`, `lmul`, `lzero`)

Written by hand (Claude, Opus 5.5).  Reviewed only by other Claude sessions (Opus 5.5, `plan/A14r_review.md`,
`plan/A14pr_review.md`); no review by a person.
`LS f γ … D` is `QS (KS f γ …) (deg f) D` (`QExt`): an
element is `u ++ v` (two lists of `deg f` integers) with value `u(γ) + √(D(γ)) · v(γ)`.  The Bool checks of a case
are stated with the closed forms `lmul f D` (the product, `= (LS …).mul` by `rfl`) and `lzero f` (both halves are
the zero list); the sign of an element is `qsgn (kMul f) (ksgn sqb) D u v` (`LS_sgn`, from `qsgn_spec`).
-/

namespace PackLean.A12

open PackLean.D28 (FE fadd fsmul)
open PackLean.A9q.PolySemT (CSem)
open PackLean.A9q.Tower (SignOk)

/-- The product of `L` on lists: `(u₁u₂ + D v₁v₂) ++ (u₁v₂ + u₂v₁)`. -/
def lmul (f : UP) (D a b : FE) : FE :=
  fadd (kMul f (a.take (f.length - 1)) (b.take (f.length - 1)))
      (kMul f D (kMul f (a.drop (f.length - 1)) (b.drop (f.length - 1)))) ++
    fadd (kMul f (a.take (f.length - 1)) (b.drop (f.length - 1)))
      (kMul f (b.take (f.length - 1)) (a.drop (f.length - 1)))

/-- Both halves are the zero list. -/
def lzero (f : UP) (a : FE) : Bool := upIsZero (a.take (f.length - 1)) && upIsZero (a.drop (f.length - 1))

/-- **`L = K[√D]`**, `K = ℤ[γ]/(f)`. -/
noncomputable def LS (f : UP) (γ : ℝ) (hf : upEval f γ = 0) (hm : monicOk f = true) (D : FE)
    (hDl : D.length = f.length - 1) (hD : 0 ≤ upEval D γ) : CSem :=
  QS (KS f γ hf hm) (f.length - 1) (fun {_} h => h) D hDl hD

section
variable {f : UP} {γ : ℝ} {hf : upEval f γ = 0} {hm : monicOk f = true} {D : FE}
  {hDl : D.length = f.length - 1} {hD : 0 ≤ upEval D γ}

theorem LS_mul : (LS f γ hf hm D hDl hD).mul = lmul f D := rfl

theorem LS_zero_eq : (LS f γ hf hm D hDl hD).zero =
    List.replicate (f.length - 1) 0 ++ List.replicate (f.length - 1) 0 := rfl

theorem LS_val (a : FE) : (LS f γ hf hm D hDl hD).val a =
    upEval (a.take (f.length - 1)) γ + √(upEval D γ) * upEval (a.drop (f.length - 1)) γ := rfl

theorem LS_val_append {u v : FE} (hu : u.length = f.length - 1) :
    (LS f γ hf hm D hDl hD).val (u ++ v) = upEval u γ + √(upEval D γ) * upEval v γ := by
  rw [LS_val, List.take_left' hu, List.drop_left' hu]

theorem LS_good_of_len {a : FE} (h : a.length = 2 * (f.length - 1)) : (LS f γ hf hm D hDl hD).good a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [qfst, List.length_take]; omega
  · show (a.take (f.length - 1)).length = f.length - 1
    simp only [List.length_take]; omega
  · show (a.drop (f.length - 1)).length = f.length - 1
    simp only [List.length_drop]; omega
  · simp [qfst, qsnd]

/-- The zero test of `L` is sound. -/
theorem LS_zero {a : FE} (h : lzero f a = true) : (LS f γ hf hm D hDl hD).val a = 0 := by
  simp only [lzero, Bool.and_eq_true] at h
  rw [LS_val, upEval_of_isZero h.1, upEval_of_isZero h.2]; ring

/-- The sign of `u + √D v` from the signs in `K` (`ksgn`). -/
theorem LS_sgn {sqb : List (ℤ × ℤ)} {Kb : ℝ} (hb : (KS f γ hf hm).Brk sqb Kb) (hKb : 0 < Kb)
    (hDl : D.length = f.length - 1) (hDpos : 0 < upEval D γ) {u v : FE} (hu : u.length = f.length - 1)
    (hv : v.length = f.length - 1) {s : Int} (h : qsgn (kMul f) (ksgn sqb) D u v = some s) :
    SignOk s (upEval u γ + upEval v γ * √(upEval D γ)) :=
  qsgn_spec (K := KS f γ hf hm) hDl hDpos (fun ha h => ksgn_spec hb hKb (fun a h => KS_zero a h) ha h) hu hv h

end

#assert_std_axioms PackLean.A12.LS PackLean.A12.LS_zero PackLean.A12.LS_sgn

end PackLean.A12
