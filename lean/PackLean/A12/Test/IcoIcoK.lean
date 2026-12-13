import PackLean.A12.Test.IcoIcoKAll

/-! # A14 stage 3: the `K` side of the icoinico near region, as real numbers

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the monic `Pf` (degree 48, `γ = lK · s₀`,
`lK = 2437548`) in `[gl, gh] / 2^4000`, `S₀ = ((3 + √5)/4) · (γ / lK)`.  One application of `KSide.kside_gen`
(the statement of `DodDodK.kside` for any pair) to the checks of `IcoIcoKAll` (`frame`, `ez_all`, `gz_all`),
`IcoIcoKZ` and the table `IcoIcoKRows.rows`, with `(ca, cb, cd) = (3, 1, 4)`: `(p*, S₀)` is in the `(q, s)` box of
`IcoIcoNearS.XS`, the four candidates have `F⁰_k(p*) − S₀ G_k(p*) = 0`, and the two W groups have real weights `wR`
within `etaS` of the integers of `WlS` with `Σ_k wR_k (∂_i F⁰_k − S₀ ∂_i G_k)(p*) = 0` (**`kside`**: the hypotheses
`hq`, `hs`, `hez`, `hwR`, `hgz` of `NearS.nearS3_main`). -/

set_option maxRecDepth 100000

namespace PackLean.A12.Test.IcoIcoK
open PackLean.A12 PackLean.A12.KTab PackLean.A12.KGrad PackLean.A12.Test.IcoIcoKD PackLean.A12.NearX
open PackLean.A12.Test
open PackLean.A12.NearS (pder)
open PackLean.A12.Test.IcoIcoNearS (XS candsS WlS etaS)
open PackLean.D28 (nth)
open PackLean.Formal.PolySemG (pEval)
open PackLean.P1k.IcoIcoEq.PEq (Pe)

theorem sig_eq : (((3 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * √5) / ((4 : ℤ) : ℝ) = ((3 : ℝ) + √5) / 4 := by
  push_cast
  ring

set_option maxHeartbeats 800000 in
theorem kside : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    ∃ pst : Fin 3 → ℝ,
      (∀ k : Fin 3, ((nth XS.qlo k 0 : ℤ) : ℝ) ≤ (XS.D : ℝ) * pst k ∧
        (XS.D : ℝ) * pst k ≤ ((nth XS.qhi k 0 : ℤ) : ℝ)) ∧
      (((nth XS.qlo 3 0 : ℤ) : ℝ) ≤ (XS.D : ℝ) * ((((3 : ℝ) + √5) / 4) * (γ / lK)) ∧
        (XS.D : ℝ) * ((((3 : ℝ) + √5) / 4) * (γ / lK)) ≤ ((nth XS.qhi 3 0 : ℤ) : ℝ)) ∧
      (∀ k < candsS.length,
        pEval Pe.ps (F0P Pe (nth candsS k cd0)) pst -
          ((((3 : ℝ) + √5) / 4) * (γ / lK)) * pEval Pe.ps (GP Pe (nth candsS k cd0)) pst = 0) ∧
      ∃ wR : ℕ → ℕ → ℝ,
        (∀ j < WlS.length, ∀ x ∈ nth WlS j [], 0 < wR j x.1 ∧ |wR j x.1 - (x.2 : ℝ)| ≤ (etaS : ℝ)) ∧
        (∀ j < WlS.length, ∀ i < 3, ((nth WlS j []).map (fun x : ℕ × ℕ => wR j x.1 *
          (pEval Pe.ps (pder i (F0P Pe (nth candsS x.1 cd0))) pst -
            ((((3 : ℝ) + √5) / 4) * (γ / lK)) * pEval Pe.ps (pder i (GP Pe (nth candsS x.1 cd0))) pst))).sum = 0) := by
  have h := KSide.kside_gen IcoIcoKAll.frame (lK := lK) (ca := 3) (cb := 1) (cd := 4) IcoIcoKZ.lK_pos (by norm_num)
    IcoIcoKZ.gens5 IcoIcoKZ.gens_len IcoIcoKZ.oneL_eq IcoIcoKZ.r_eq IcoIcoKZ.s0n_eq IcoIcoKZ.head IcoIcoKRows.rows
    IcoIcoKZ.W_pos IcoIcoKZ.ps_eq IcoIcoKZ.qbox IcoIcoKZ.sbox IcoIcoKAll.ez_all IcoIcoKZ.wlen IcoIcoKZ.wsg
    IcoIcoKAll.gz_all
  simp only [sig_eq] at h
  exact h

#assert_std_axioms PackLean.A12.Test.IcoIcoK.kside

end PackLean.A12.Test.IcoIcoK
