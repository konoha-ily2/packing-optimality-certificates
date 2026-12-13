import PackLean.A12.Test.DodDodKRows
import PackLean.A12.Test.DodDodKE0
import PackLean.A12.Test.DodDodKE1
import PackLean.A12.Test.DodDodKE2
import PackLean.A12.Test.DodDodKE3
import PackLean.A12.Test.DodDodKG0
import PackLean.A12.Test.DodDodKG1
import PackLean.A12.Test.DodDodKG2
import PackLean.A12.KSide

/-! # A14 (2026-12-08): the `K` side of the dodindod near region from `KSide.kside_gen`

Written by hand (Claude, Opus 5.5); no third-party review.  Design: `plan/A12f_design.md` §23.4 item 2.  The
statement of `kside` is word for word the one of 2026-12-07 (then proved by hand for dodindod, commit `bb49d6db0`);
since 2026-12-08 it is one application of the pair-independent `KSide.kside_gen` with `(ca, cb, cd) = (2, 1, 2)`
(`S₀ = ((2 + √5)/2) · (γ / lK) = (1 + √5/2) · (γ / lK)`), one W group, the scale `mL = [Mw · 1]` and the weights
`[omL]`.

The facts of the generated `DodDodKZ` are used as they are, except the sign checks of the weights: `DodDodKZ.wsg`
compares `ω_k` with `((c̄_k ∓ eta) Mw) · 1`, `KSideB.wsgB` compares it with `(c̄_k ∓ eta) · (Mw · 1)`.  The two are
the same lists of integers; instead of a lemma, `wlen` and `wsg` below are checked again by the kernel in the
form of `KSideB` (as the generator of icoinico writes them). -/

set_option maxRecDepth 100000

namespace PackLean.A12.Test.DodDodK
open PackLean.A12 PackLean.A12.KTab PackLean.A12.KGrad PackLean.A12.KSideB PackLean.A12.Test.DodDodKD
open PackLean.A12.NearX
open PackLean.A12.Test
open PackLean.A12.NearS (pder wFs)
open PackLean.A12.Test.DodDodNearS (XS candsS ezS WlS etaS)
open PackLean.D28 (FE fadd fsmul nth)
open PackLean.Formal.PolySemG (pEval)
open PackLean.P1k.DodDodEq.PEq (Pe)
open PackLean.A12.KSide (FrameB)

theorem lsg_eq (x : List ℤ) : lsg x = lsgF Pf sqb Dp x := rfl

theorem fsmul_one (x : FE) : fsmul 1 x = x := by simp [fsmul]

theorem sig_eq : (((2 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * √5) / ((2 : ℤ) : ℝ) = 1 + √5 / 2 := by
  push_cast
  ring

theorem frame : FrameB Pf gl gh DG 3600 sqb oneK xg Dp r5 kR := by
  obtain ⟨_, _, hol, hxl, hdl, hr5l, _, _⟩ := DodDodKZ.shape
  have h2 : Pf.length - 2 = 27 := by have := DodDodKZ.pf_len; omega
  have h3 : Pf.length - 3 = 26 := by have := DodDodKZ.pf_len; omega
  exact ⟨DodDodKZ.monic, DodDodKZ.root, DodDodKZ.sqb_len, DodDodKZ.brk, by rw [h2]; exact DodDodKZ.one_eq,
    by rw [h3]; exact DodDodKZ.xg_eq, hol, hxl, hdl, hr5l, DodDodKZ.dp_pos, DodDodKZ.r5_sq, DodDodKZ.r5_pos,
    DodDodKZ.kR_pos⟩

theorem gens_len : lensB (2 * (Pf.length - 1)) gens = true := by
  have h := DodDodKZ.shape.2.1
  simp only [List.all_eq_true, beq_iff_eq] at h
  simp only [lensB, List.all_eq_true, decide_eq_true_eq]
  exact h

theorem s0n_eq : s0n = kMul Pf (fadd (fsmul (2 * kR) oneK) (fsmul 1 r5)) xg ++
    List.replicate (Pf.length - 1) 0 := by
  rw [fsmul_one]; exact DodDodKZ.s0n_eq

theorem W_pos : lsgF Pf sqb Dp (nth gens 3 []) = some 1 := by
  rw [← lsg_eq]; exact DodDodKZ.W_pos

theorem qbox : ∀ i < 3,
    lsgF Pf sqb Dp (fadd (fsmul XS.D (nth gens i [])) (fsmul (-(nth XS.qlo i 0)) (nth gens 3 []))) = some 1 ∧
    lsgF Pf sqb Dp (fadd (fsmul (nth XS.qhi i 0) (nth gens 3 [])) (fsmul (-XS.D) (nth gens i []))) = some 1 := by
  intro i hi
  rw [← lsg_eq, ← lsg_eq]
  exact DodDodKZ.qbox i hi

theorem sbox :
    lsgF Pf sqb Dp (fadd (fsmul XS.D s0n) (fsmul (-(2 * kR * lK * nth XS.qlo 3 0)) oneL)) = some 1 ∧
    lsgF Pf sqb Dp (fadd (fsmul (2 * kR * lK * nth XS.qhi 3 0) oneL) (fsmul (-XS.D) s0n)) = some 1 := by
  rw [← lsg_eq, ← lsg_eq]
  exact DodDodKZ.sbox

theorem ez_all : ∀ k < candsS.length,
    wfB (F0P Pe (nth candsS k cd0)) = true ∧ wfB (GP Pe (nth candsS k cd0)) = true ∧
    eZeroT (lmul Pf Dp) (lzero Pf) (List.replicate (Pf.length - 1) 0 ++ List.replicate (Pf.length - 1) 0)
      tab kR 4 (2 * kR * lK) s0n (F0P Pe (nth candsS k cd0)) (GP Pe (nth candsS k cd0)) = true := by
  intro k hk
  rw [DodDodKZ.ncand] at hk
  interval_cases k
  · exact ⟨DodDodKE0.wf.1, DodDodKE0.wf.2, DodDodKE0.ez⟩
  · exact ⟨DodDodKE1.wf.1, DodDodKE1.wf.2, DodDodKE1.ez⟩
  · exact ⟨DodDodKE2.wf.1, DodDodKE2.wf.2, DodDodKE2.ez⟩
  · exact ⟨DodDodKE3.wf.1, DodDodKE3.wf.2, DodDodKE3.ez⟩

theorem nwl : WlS.length = 1 := by rw [DodDodKZ.wl_eq]; rfl

theorem gz_all : ∀ j < WlS.length, ∀ i < 3,
    gradZeroTW (lmul Pf Dp) (lzero Pf) (List.replicate (Pf.length - 1) 0 ++ List.replicate (Pf.length - 1) 0)
      tab kR 4 (2 * kR * lK) s0n i (wFs Pe candsS (fun k => nth (nth [omL] j []) k []) (nth WlS j [])) = true := by
  intro j hj i hi
  rw [nwl] at hj
  have e : nth [omL] 0 [] = omL := rfl
  interval_cases j <;> interval_cases i <;> simp only [e]
  · exact DodDodKG0.gz
  · exact DodDodKG1.gz
  · exact DodDodKG2.gz

set_option maxHeartbeats 0 in
theorem wlen : wlenB (2 * (Pf.length - 1)) candsS.length WlS [omL] [fsmul Mw oneL] = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem wsg : wsgB (lsgF Pf sqb Dp) WlS etaS [omL] [fsmul Mw oneL] = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem kside : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    ∃ pst : Fin 3 → ℝ,
      (∀ k : Fin 3, ((nth XS.qlo k 0 : ℤ) : ℝ) ≤ (XS.D : ℝ) * pst k ∧
        (XS.D : ℝ) * pst k ≤ ((nth XS.qhi k 0 : ℤ) : ℝ)) ∧
      (((nth XS.qlo 3 0 : ℤ) : ℝ) ≤ (XS.D : ℝ) * ((1 + √5 / 2) * (γ / lK)) ∧
        (XS.D : ℝ) * ((1 + √5 / 2) * (γ / lK)) ≤ ((nth XS.qhi 3 0 : ℤ) : ℝ)) ∧
      (∀ k < candsS.length, nth ezS k false = true →
        pEval Pe.ps (F0P Pe (nth candsS k cd0)) pst -
          ((1 + √5 / 2) * (γ / lK)) * pEval Pe.ps (GP Pe (nth candsS k cd0)) pst = 0) ∧
      ∃ wR : ℕ → ℕ → ℝ,
        (∀ j < WlS.length, ∀ x ∈ nth WlS j [], 0 < wR j x.1 ∧ |wR j x.1 - (x.2 : ℝ)| ≤ (etaS : ℝ)) ∧
        (∀ j < WlS.length, ∀ i < 3, ((nth WlS j []).map (fun x : ℕ × ℕ => wR j x.1 *
          (pEval Pe.ps (pder i (F0P Pe (nth candsS x.1 cd0))) pst -
            ((1 + √5 / 2) * (γ / lK)) * pEval Pe.ps (pder i (GP Pe (nth candsS x.1 cd0))) pst))).sum = 0) := by
  have h := KSide.kside_gen frame (lK := lK) (ca := 2) (cb := 1) (cd := 2) DodDodKZ.lK_pos (by norm_num)
    DodDodKZ.shape.1 gens_len DodDodKZ.oneL_eq DodDodKZ.r_eq s0n_eq DodDodKZ.head DodDodKRows.rows
    W_pos DodDodKZ.ps_eq qbox sbox ez_all wlen wsg gz_all
  simp only [sig_eq] at h
  obtain ⟨γ, hγ, hf, pst, hq, hs, hez, wR, hwR, hgz⟩ := h
  exact ⟨γ, hγ, hf, pst, hq, hs, fun k hk _ => hez k hk, wR, hwR, hgz⟩

#assert_std_axioms PackLean.A12.Test.DodDodK.kside

end PackLean.A12.Test.DodDodK
