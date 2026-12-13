import PackLean.A12.Poly1Sem
import PackLean.D28.Core
import PackLean.AxiomAudit

/-!
# A14 (2026-12-08): from the monic polynomial `Pf` of `γ = lK · s` back to the polynomial `f0` of the paper

Written by hand (Claude, Opus 5.5); no third-party review.  Design: `plan/A12f_design.md` §23.4 item 5
(`plan/A14r_review.md`, minor item 1).

The theorems `octinoct_s0`, `dodindod_s0`, `icoinico_s0` are stated with the monic integer polynomial `Pf` of
`γ = lK · s₀`.  The polynomial `f0` of the paper (`f6_*_poly`, leading coefficient `lead`) is related to it by
`Pf[i] · lead = f0[i] · lK^(d − i)`, a Bool check on the coefficients.  Here:

* **`upEval_bridge`**: from that check, `Pf(lK · s) · lead = lK^d · f0(s)` for every real `s`.
* **`root_bridge`**: a root `γ` of `Pf` gives the root `γ / lK` of `f0` (`lK ≠ 0`).
-/

namespace PackLean.A12.Bridge

open PackLean.A12
open PackLean.D28 (nth)

/-- Coefficientwise `a[i] · lead = b[i] · lK^(len − 1 − i)` gives `a(lK s) · lead = lK^(len − 1) · b(s)`. -/
theorem upEval_scale (lead lK : ℤ) (s : ℝ) : ∀ (a b : UP), a.length = b.length →
    (∀ i < a.length, nth a i 0 * lead = nth b i 0 * lK ^ (a.length - 1 - i)) →
    upEval a (lK * s) * lead = (lK : ℝ) ^ (a.length - 1) * upEval b s
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, hl, h => by
    have hl' : a.length = b.length := by simpa using hl
    have h0 : x * lead = y * lK ^ a.length := by simpa [nth] using h 0 (by simp)
    have ih := upEval_scale lead lK s a b hl' (fun i hi => by
      have h1 := h (i + 1) (by simp only [List.length_cons]; omega)
      have e : (x :: a).length - 1 - (i + 1) = a.length - 1 - i := by simp only [List.length_cons]; omega
      rw [e] at h1
      simpa [nth] using h1)
    have h0r : (x : ℝ) * lead = y * (lK : ℝ) ^ a.length := by exact_mod_cast h0
    have key : (lK : ℝ) ^ a.length * upEval b s = lK * ((lK : ℝ) ^ (a.length - 1) * upEval b s) := by
      cases b with
      | nil => simp
      | cons z b' =>
        have e : a.length = (a.length - 1) + 1 := by rw [hl']; simp
        rw [e, pow_succ]; simp only [Nat.add_sub_cancel]; ring
    have e1 : (x :: a).length - 1 = a.length := by simp
    rw [e1]
    simp only [upEval_cons]
    linear_combination h0r + (lK : ℝ) * s * ih - s * key

/-- **The bridge**: `Pf(lK · s) · lead = lK^d · f0(s)` from the check of the coefficients. -/
theorem upEval_bridge {Pf f0 : UP} {lead lK : ℤ}
    (h : ((List.range Pf.length).all fun i =>
      decide (nth Pf i 0 * lead = nth f0 i 0 * lK ^ (Pf.length - 1 - i))) = true)
    (hl : f0.length = Pf.length) (s : ℝ) :
    upEval Pf (lK * s) * lead = (lK : ℝ) ^ (Pf.length - 1) * upEval f0 s :=
  upEval_scale lead lK s Pf f0 hl.symm (fun i hi => by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h i hi)

/-- A root `γ` of `Pf` gives the root `γ / lK` of `f0`. -/
theorem root_bridge {Pf f0 : UP} {lead lK : ℤ}
    (h : ((List.range Pf.length).all fun i =>
      decide (nth Pf i 0 * lead = nth f0 i 0 * lK ^ (Pf.length - 1 - i))) = true)
    (hl : f0.length = Pf.length) (hlK : lK ≠ 0) {γ : ℝ} (hf : upEval Pf γ = 0) :
    upEval f0 (γ / lK) = 0 := by
  have hlK' : (lK : ℝ) ≠ 0 := by exact_mod_cast hlK
  have hb := upEval_bridge h hl (γ / lK)
  rw [mul_div_cancel₀ γ hlK', hf, zero_mul] at hb
  rcases mul_eq_zero.1 hb.symm with h1 | h1
  · exact absurd h1 (pow_ne_zero _ hlK')
  · exact h1

end PackLean.A12.Bridge

#assert_std_axioms PackLean.A12.Bridge.upEval_scale PackLean.A12.Bridge.upEval_bridge
  PackLean.A12.Bridge.root_bridge
