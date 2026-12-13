import PackLean.A12.Test.IcoIcoNearSAll
import PackLean.A12.NearS3Sound
import PackLean.A12.Test.IcoIcoK
import PackLean.P1k.IcoIcoEq

/-!
# A14 stage 3: **the near region of icoinico at the exact centre**, through `NearS.nearS3_main`

Written by hand (Claude, Opus 5.5); no third-party review.  The 174 leaves of `nearRunS3`
(`IcoIcoNearSAll.near_run`, 18 of them second-order with approximate weights, the 55 with both `λ` and `δ`
first-order), the `K` facts (`IcoIcoK.kside`: the box of `(p*, S₀)`, `Φ_k(p*) = 0`, real weights within `etaS` of `WlS` with gradZero) and the facts about `Pe` alone
(the bracket, `WF`, `Dens`, the length of `minv`, the cover `|p*| + ρ₀ ≤ ρ₁`), as in `OctOctNearSMain`.
`S₀ = ((3 + √5)/4) · (γ / lK)` with `γ` the root of `Pf` (`γ = lK s₀`).
-/

namespace PackLean.A12.Test.IcoIcoNearSMain
open PackLean.D28 (FE nth)
open PackLean.D16 (Prob sqbOk pieceOk groupOk boundsOk)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.PolySemG (BracketG maskOf bracket_of_sqbOk pEval)
open PackLean.Formal.D16Bridge (bridgeOk)
open PackLean.RD2.CaFarOnlyL (farConstsOk)
open PackLean.A12 PackLean.A12.NearX PackLean.A12.Test PackLean.A12.Test.IcoIcoKD
open PackLean.A12.Test.IcoIcoNearS (XS candsS ezS WlS etaS facesS)
open PackLean.P1k.IcoIcoEq.PEq (Pe)

set_option maxRecDepth 100000

theorem minv_len : ∀ c ∈ candsS, ∀ v ∈ c.minv, LenV Pe.ps v := by
  have h : (candsS.all fun c => c.minv.all fun v => v.length == 3 && v.all (fun a => a.length == 2)) = true := by
    decide +kernel
  have hps : Pe.ps.length = 1 := by decide +kernel
  intro c hc v hv
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h c hc v hv
  exact ⟨h1, fun a ha => by simp [Len, hps, h2 a ha]⟩

/-- `qlo = −qhi` on the three `p*` axes and `qhi_i · rden + r0 · D ≤ r1 · rden`. -/
theorem cover_ok : ((List.range 3).all fun i =>
    nth XS.qlo i 0 == -nth XS.qhi i 0 && decide (0 ≤ nth XS.qhi i 0) &&
    decide (nth XS.qhi i 0 * Pe.rden + Pe.r0 * XS.D ≤ XS.r1 * Pe.rden)) = true := by decide +kernel

theorem cover {pst : Fin 3 → ℝ}
    (hq : ∀ k : Fin 3, ((nth XS.qlo k 0 : ℤ) : ℝ) ≤ (XS.D : ℝ) * pst k ∧
      (XS.D : ℝ) * pst k ≤ ((nth XS.qhi k 0 : ℤ) : ℝ))
    (hrden : (0 : ℝ) < Pe.rden) :
    ∀ i, |pst i| + (Pe.r0 : ℝ) / Pe.rden ≤ (XS.r1 : ℝ) / XS.D := by
  intro i
  have h := cover_ok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, _⟩, hc⟩ := h i i.isLt
  have hD : (0 : ℝ) < XS.D := by have : (0 : ℤ) < XS.D := by decide +kernel
                                 exact_mod_cast this
  obtain ⟨h1, h2⟩ := hq i
  rw [hlo] at h1
  have hc' : ((nth XS.qhi i 0 : ℤ) : ℝ) * Pe.rden + (Pe.r0 : ℝ) * XS.D ≤ (XS.r1 : ℝ) * Pe.rden := by
    exact_mod_cast hc
  have habs : |pst i| ≤ ((nth XS.qhi i 0 : ℤ) : ℝ) / XS.D := by
    rw [le_div_iff₀ hD, show |pst i| * (XS.D : ℝ) = |(XS.D : ℝ) * pst i| by rw [abs_mul, abs_of_pos hD]; ring,
      abs_le]
    push_cast at h1
    exact ⟨by linarith only [h1], h2⟩
  calc |pst i| + (Pe.r0 : ℝ) / Pe.rden ≤ ((nth XS.qhi i 0 : ℤ) : ℝ) / XS.D + (Pe.r0 : ℝ) / Pe.rden := by
        linarith only [habs]
    _ ≤ (XS.r1 : ℝ) / XS.D := by
      rw [div_add_div _ _ hD.ne' hrden.ne', div_le_div_iff₀ (mul_pos hD hrden) hD]
      nlinarith only [hc', hD]

/-- **The near region of icoinico**: every feasible point of the LP over the chart-0 cube has `S₀ ≤ S`,
`S₀ = ((3 + √5)/4) · (γ / lK)`. -/
theorem near_eq_s : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    ∀ {R : M3} {u : Fin 3 → ℝ}, Charts.ChartPt R Pe.rden 0 u → (∀ i, |u i| ≤ Pe.r0) →
      ∀ {t : E3} {S : ℝ}, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe) R t S →
        ((3 + √5) / 4) * (γ / lK) ≤ S := by
  obtain ⟨γ, hγ, hf, pst, hq, hs, hez, wR, hwR, hgz⟩ := IcoIcoK.kside
  refine ⟨γ, hγ, hf, fun hc hu _ _ hLP => ?_⟩
  have hbr := PackLean.P1k.IcoIcoEq.bridge_ok
  simp only [bridgeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hbr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwfo, hmask⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hbr
  have hco := PackLean.P1k.IcoIcoEq.consts_ok
  simp only [farConstsOk, Bool.and_eq_true, decide_eq_true_eq] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqb, hpiece⟩, _⟩, hbnd⟩, hdv⟩, hdn⟩, hdn0⟩, hdp⟩, _⟩, _⟩, hrden⟩ := hco
  have hwf := wf_of_ok hwfo
  obtain ⟨hsd, htd, _, _⟩ := D16Main.bnd_parts hbnd
  have hd : Dens Pe := ⟨hdn, hdv, hdn0, hdp, D16Main.d0den_of hpiece, hsd, htd⟩
  have hb : BracketG Pe.sqb (maskOf Pe.ps) ((2 : ℝ) ^ Pe.sqk) := by
    have := bracket_of_sqbOk hsqb; rwa [hmask] at this
  have hKb : (0 : ℝ) < 2 ^ Pe.sqk := by positivity
  have hrd : (0 : ℝ) < Pe.rden := by exact_mod_cast hrden
  exact NearS.nearS3_main hb hKb hwf hd hrden IcoIcoNearSAll.near_run minv_len hq hs (fun k hk _ => hez k hk) hwR hgz
    (cover hq hrd) hc hu hLP

#assert_std_axioms PackLean.A12.Test.IcoIcoNearSMain.near_eq_s

end PackLean.A12.Test.IcoIcoNearSMain
