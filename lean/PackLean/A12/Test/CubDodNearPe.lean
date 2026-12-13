import PackLean.A12.NearQxSound
import PackLean.A12.Test.CubDodNear
import PackLean.P1k.CubDodEq

/-!
# A12 stage 4: `nearX_main` for cubindod with the constants of `Pe` discharged

The hypotheses of `NearX.nearX_main` that are facts about `Pe` and the near-region data alone (the bracket,
`WF`, `Dens`, `0 < rden`, the length of the candidates' `minv`, and the cover `|p*| + ρ₀ ≤ ρ₁`) are taken here
from `P1k.CubDodEq` (`consts_ok`, `bridge_ok`) and small `decide`s.  What is left (**`near_of`**): the Bool of
the 24 leaves (`nearRunX`), and the `K` facts `hq`, `hs`, `hez` about `(p*, S₀)`.
-/

namespace PackLean.A12.Test.CubDodNearPe

open PackLean.D28 (FE nth)
open PackLean.D16 (Prob sqbOk pieceOk groupOk boundsOk)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.PolySemG (BracketG maskOf bracket_of_sqbOk pEval)
open PackLean.Formal.D16Bridge (bridgeOk)
open PackLean.RD2.CaFarOnlyL (farConstsOk)
open PackLean.A12.NearX
open PackLean.A12.Test.CubDodNear
open PackLean.P1k.CubDodEq.PEq (Pe)

set_option maxRecDepth 100000

theorem minv_len : ∀ c ∈ cands, ∀ v ∈ c.minv, LenV Pe.ps v := by
  have h : (cands.all fun c => c.minv.all fun v => v.length == 3 && v.all (fun a => a.length == 2)) = true := by
    decide +kernel
  have hps : Pe.ps.length = 1 := by decide +kernel
  intro c hc v hv
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h c hc v hv
  exact ⟨h1, fun a ha => by simp [Len, hps, h2 a ha]⟩

/-- `qlo = −qhi` on the three `p*` axes and `qhi_i · rden + r0 · D ≤ r1 · rden`. -/
theorem cover_ok : ((List.range 3).all fun i =>
    nth X.qlo i 0 == -nth X.qhi i 0 && decide (0 ≤ nth X.qhi i 0) &&
    decide (nth X.qhi i 0 * Pe.rden + Pe.r0 * X.D ≤ X.r1 * Pe.rden)) = true := by decide +kernel

theorem cover {pst : Fin 3 → ℝ}
    (hq : ∀ k : Fin 3, ((nth X.qlo k 0 : ℤ) : ℝ) ≤ (X.D : ℝ) * pst k ∧ (X.D : ℝ) * pst k ≤ ((nth X.qhi k 0 : ℤ) : ℝ))
    (hrden : (0 : ℝ) < Pe.rden) :
    ∀ i, |pst i| + (Pe.r0 : ℝ) / Pe.rden ≤ (X.r1 : ℝ) / X.D := by
  intro i
  have h := cover_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, _⟩, hc⟩ := h i i.isLt
  have hD : (0 : ℝ) < X.D := by have : (0 : ℤ) < X.D := by decide +kernel
                                exact_mod_cast this
  obtain ⟨h1, h2⟩ := hq i
  rw [hlo] at h1
  have hc' : ((nth X.qhi i 0 : ℤ) : ℝ) * Pe.rden + (Pe.r0 : ℝ) * X.D ≤ (X.r1 : ℝ) * Pe.rden := by
    exact_mod_cast hc
  have habs : |pst i| ≤ ((nth X.qhi i 0 : ℤ) : ℝ) / X.D := by
    rw [le_div_iff₀ hD, show |pst i| * (X.D : ℝ) = |(X.D : ℝ) * pst i| by rw [abs_mul, abs_of_pos hD]; ring,
      abs_le]
    push_cast at h1
    exact ⟨by linarith, h2⟩
  calc |pst i| + (Pe.r0 : ℝ) / Pe.rden ≤ ((nth X.qhi i 0 : ℤ) : ℝ) / X.D + (Pe.r0 : ℝ) / Pe.rden := by linarith
    _ ≤ (X.r1 : ℝ) / X.D := by
      rw [div_add_div _ _ hD.ne' hrden.ne', div_le_div_iff₀ (mul_pos hD hrden) hD]
      nlinarith

/-- **The cubindod near region, given the leaves and the `K` facts.** -/
theorem near_of {pst : Fin 3 → ℝ} {S0 : ℝ}
    (hrun : nearRunX Pe X cands ez faces = true)
    (hq : ∀ k : Fin 3, ((nth X.qlo k 0 : ℤ) : ℝ) ≤ (X.D : ℝ) * pst k ∧ (X.D : ℝ) * pst k ≤ ((nth X.qhi k 0 : ℤ) : ℝ))
    (hs : ((nth X.qlo 3 0 : ℤ) : ℝ) ≤ (X.D : ℝ) * S0 ∧ (X.D : ℝ) * S0 ≤ ((nth X.qhi 3 0 : ℤ) : ℝ))
    (hez : ∀ k < cands.length, nth ez k false = true →
      pEval Pe.ps (F0P Pe (nth cands k cd0)) pst - S0 * pEval Pe.ps (GP Pe (nth cands k cd0)) pst = 0)
    {R : M3} {u : Fin 3 → ℝ} (hc : Charts.ChartPt R Pe.rden 0 u) (hu : ∀ i, |u i| ≤ Pe.r0)
    {t : E3} {S : ℝ}
    (hLP : polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe) R t S) :
    S0 ≤ S := by
  have hbr := PackLean.P1k.CubDodEq.bridge_ok
  simp only [bridgeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hbr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwfo, hmask⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hbr
  have hco := PackLean.P1k.CubDodEq.consts_ok
  simp only [farConstsOk, Bool.and_eq_true, decide_eq_true_eq] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqb, hpiece⟩, _⟩, hbnd⟩, hdv⟩, hdn⟩, hdn0⟩, hdp⟩, _⟩, _⟩, hrden⟩ := hco
  have hwf := wf_of_ok hwfo
  obtain ⟨hsd, htd, _, _⟩ := D16Main.bnd_parts hbnd
  have hd : Dens Pe := ⟨hdn, hdv, hdn0, hdp, D16Main.d0den_of hpiece, hsd, htd⟩
  have hb : BracketG Pe.sqb (maskOf Pe.ps) ((2 : ℝ) ^ Pe.sqk) := by
    have := bracket_of_sqbOk hsqb; rwa [hmask] at this
  have hKb : (0 : ℝ) < 2 ^ Pe.sqk := by positivity
  have hrd : (0 : ℝ) < Pe.rden := by exact_mod_cast hrden
  exact nearX_main hb hKb hwf hd hrden hrun minv_len hq hs hez (cover hq hrd) hc hu hLP

#assert_std_axioms PackLean.A12.Test.CubDodNearPe.near_of

end PackLean.A12.Test.CubDodNearPe
