import PackLean.Formal.TetintPoly
import PackLean.A15.GCore

/-!
# A15 stage 1: 6-variable `D40.Poly` ((h, k′, p₁, p₂, p₃, g))

Design notes §0, §2, §10 item 1 (`plan/A15_design.md`, authors' working notes). For the equality form, the exponent lists of `D40.Poly` get a 6th variable g
(the root `gX` of Q5). The semantic lemmas for sums and products in `Formal/TetintPoly` (`pv_padd`, `pv_psmul`, `pmul_spec`, etc.)
are general in `WF n`, so they apply unchanged. Only `pconst`, `pvar` (`zm5`) and
`TetintLocalForm.PV` (`WF 5`) are fixed to length 5, so the length-6 versions `pconst6`, `pvar6`, `PV6` are given here.
-/

namespace PackLean.A15

open PackLean.D40 (Mono Poly padd psmul psub psum pmul incAt)
open PackLean.Formal.TetintPoly

noncomputable section

variable (x : ℕ → ℝ)

theorem pv_pconst6 (c : ℤ) : pv (pconst6 c) x = c := by
  unfold pconst6
  split_ifs with h
  · have : c = 0 := by simpa using h
    simp [this]
  · simp [zm6, mval]

theorem pv_pvar6 (i : ℕ) (hi : i < 6) : pv (pvar6 i) x = x i := by
  simp only [pvar6, pv_cons, pv_nil, add_zero, Int.cast_one, one_mul]
  rw [mval_incAt zm6 i (by simpa [zm6] using hi)]
  simp [zm6, mval]

theorem pconst6_WF (c : ℤ) : WF 6 (pconst6 c) := by
  unfold pconst6; split_ifs
  · intro e he; simp at he
  · intro e he; simp at he; rw [he]; rfl

theorem pvar6_WF (i : ℕ) : WF 6 (pvar6 i) := by
  intro e he; simp [pvar6] at he; rw [he, incAt_length]; rfl

/-- The value of the 6-variable polynomial p at x is v (length-6 form of `TetintLocalForm.PV`). -/
def PV6 (p : Poly) (v : ℝ) : Prop := WF 6 p ∧ pv p x = v

variable {x}

theorem PV6.congr {p : Poly} {a b : ℝ} (h : PV6 x p a) (e : a = b) : PV6 x p b := e ▸ h

theorem PV6.add {p q : Poly} {a b : ℝ} (hp : PV6 x p a) (hq : PV6 x q b) : PV6 x (padd p q) (a + b) :=
  ⟨padd_WF hp.1 hq.1, by rw [pv_padd, hp.2, hq.2]⟩

theorem PV6.smul (c : ℤ) {p : Poly} {a : ℝ} (hp : PV6 x p a) : PV6 x (psmul c p) (c * a) :=
  ⟨psmul_WF c hp.1, by rw [pv_psmul, hp.2]⟩

theorem PV6.sub {p q : Poly} {a b : ℝ} (hp : PV6 x p a) (hq : PV6 x q b) : PV6 x (psub p q) (a - b) :=
  ⟨psub_WF hp.1 hq.1, by rw [pv_psub, hp.2, hq.2]⟩

theorem PV6.mul {p q : Poly} {a b : ℝ} (hp : PV6 x p a) (hq : PV6 x q b) : PV6 x (pmul p q) (a * b) :=
  ⟨pmul_WF hp.1 hq.1, by rw [pv_pmul x hp.1 hq.1, hp.2, hq.2]⟩

theorem PV6.const (c : ℤ) : PV6 x (pconst6 c) c := ⟨pconst6_WF c, pv_pconst6 x c⟩

theorem PV6.var (i : ℕ) (hi : i < 6) : PV6 x (pvar6 i) (x i) := ⟨pvar6_WF i, pv_pvar6 x i hi⟩

/-- Small example (check of §10 item 1): (h + g)·(h − g) = h² − g² via the value of the 6-variable `pmul`. -/
example : PV6 x (pmul (padd (pvar6 0) (pvar6 5)) (psub (pvar6 0) (pvar6 5))) (x 0 ^ 2 - x 5 ^ 2) :=
  ((PV6.var 0 (by norm_num)).add (PV6.var 5 (by norm_num))).mul
    ((PV6.var 0 (by norm_num)).sub (PV6.var 5 (by norm_num))) |>.congr (by ring)

end

end PackLean.A15
