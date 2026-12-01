import PackLean.RD2.CaSandwichL

/-!
# P1k stage 1b (2026-11-29): the far region alone, with rule Ca and local boxes (`far_onlyCL`)

Written by hand (Claude, Opus 5.5); no third-party review. For the equality cases `s* = s₀` of P1
(§6.7), the far region is the claim "outside the local cube around `R̂`, `ω ≥ S̄`" with a rational
target `S̄ > C₀ s₀`. This file states exactly that from a rule Ca run with local boxes (`cfarRunL`),
using `CaSandwichL.far_mainCL` and the same Boolean bridge as `CaSandwichL.d16_certCL` (with no
local candidates). The local cube itself is **not** handled here (it is the local certificate's job,
checked outside Lean for these cases).

* **`far_onlyCL`**: if the LP of the pair is feasible at `(R, t, S)`, then some `Q ∈ SO(3)` (a
  representative of the orbit of `R`) is feasible at the same `S`, and either `S̄ ≤ S` or the chart-0
  point of `Q` lies in the cube `|uᵢ| ≤ r0` (`r0 = ρ₀ · rden`).
-/

namespace PackLean.RD2.CaFarOnlyL

open PackLean.D28 (FE)
open PackLean.D16 (Prob sqbOk pieceOk groupOk boundsOk)
open PackLean.D16.KSegR (sbOk)
open PackLean.RD2
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.Polytope (dot Cert okParts OkParts hsubv_of_ok getD_mem)
open PackLean.Formal.PolySemG (BracketG maskOf bracket_of_sqbOk)
open PackLean.Formal.D16Bridge (bridgeOk Vs_eq N_eq lenV_nrm hPT_of D_one hball_of pos_of_fpos)
open PackLean.RD2.CaSandwichL (far_mainCL)
open scoped Matrix

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The constants the far region needs: `D16.constsOk` without `containerOk` and `upperOk` (the upper
bound at `P.sstar` is not a far-region fact; for the equality cases `P.sstar` is only the target). -/
def farConstsOk (P : Prob) : Bool :=
  sqbOk P && pieceOk P && groupOk P && boundsOk P &&
  decide (0 < P.dv) && decide (0 < P.dn) && decide (0 < P.dn0) && decide (0 < P.dp) && decide (0 < P.dg) &&
  decide (0 < P.dk) && decide (0 < P.rden)

/-- **The far region with rule Ca and local boxes.** -/
theorem far_onlyCL {P : Prob} {qa : ℕ} {sb : ℤ × ℕ} {cK cT : Cert} {hs : List (List (List FE))} {dh : ℕ}
    (hco : farConstsOk P = true) (hqa : 0 < qa)
    {toks : List CTokL} (hfar : (cfarRunL P qa sb toks).1 = true) (hsb : sbOk P sb = true)
    (hbr : bridgeOk P cK cT hs dh [] = true) :
    ∀ R ∈ SO3, ∀ (t : E3) (S : ℝ),
      polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S →
      ∃ Q ∈ SO3, (∃ t' : E3, polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) Q t' S) ∧
        (Sb P ≤ S ∨ ∃ u, Charts.ChartPt Q P.rden 0 u ∧ ∀ i, |u i| ≤ P.r0) := by
  simp only [bridgeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hbr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwfo, hmask⟩, _⟩, hd0p⟩, _⟩, hn0p⟩, _⟩, hcK⟩, hKps⟩, hKv⟩, hKdv⟩,
    hKoff⟩, hKdoff⟩, hKball⟩, _⟩, hcT⟩, hTps⟩, hTv⟩, hTdv⟩, hTn⟩, hTdn⟩, hToff⟩ := hbr
  simp only [farConstsOk, Bool.and_eq_true, decide_eq_true_eq] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqb, hpiece⟩, hgrp⟩, hbnd⟩, hdv⟩, hdn⟩, hdn0⟩, hdp⟩, hdg⟩, hdk⟩, hrden⟩ := hco
  have hwf := wf_of_ok hwfo
  obtain ⟨hsd, htd, htn, _⟩ := D16Main.bnd_parts hbnd
  have hd : Dens P := ⟨hdn, hdv, hdn0, hdp, D16Main.d0den_of hpiece, hsd, htd⟩
  have hTr : 0 < Tr P := by
    unfold Tr
    have : (0 : ℝ) < P.tt.1 := by exact_mod_cast htn
    have : (0 : ℝ) < P.tt.2 := by exact_mod_cast htd
    positivity
  have HK := okParts hcK
  have hD0 : 0 < D0r P := by
    unfold D0r
    have := pos_of_fpos hwf.pos hwf.d0 hd0p
    have : (0 : ℝ) < P.d0.den := by exact_mod_cast hd.d0
    positivity
  have hnn := fval_fdot hwf.nb hwf.n0 hwf.n0
  have hN0 : 0 < dot (N0v P) (N0v P) := by
    have := pos_of_fpos hwf.pos hnn.1 hn0p
    rw [N0v, dot_vec, ← hnn.2]
    have : (0 : ℝ) < P.dn0 := by exact_mod_cast hd.dn0
    positivity
  have hKVs : cK.Vs = Vv P '' {l | l < P.verts.length} := by
    rw [Vs_eq HK P.nb]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, hKv, Vv, hKps, hKdv]
  have hKD : cK.D = D0r P := by rw [Cert.D, D0r, hKps, hKoff, hKdoff]
  have hnv : 0 < P.verts.length := by rw [← hKv]; exact HK.nv
  have hball := hball_of (V := Vv P) hnv (NK := cK.N) (mk := cK.normals.length) hD0.le hN0
    (fun x hx => by rw [← hKVs]; exact hsubv_of_ok hcK fun f hf => by rw [hKD]; exact hx f hf)
    (fun f hf => by
      have hn := lenV_nrm HK hf
      rw [hKps] at hn
      have hm := fval_fdot hwf.nb hn hn
      have h0 := nonneg_of_fnn hwf.pos (len_fsub (len_fsmul _ hnn.1) (len_fsmul _ hm.1))
        (hKball _ (getD_mem [] hf))
      rw [fval_fsub (len_fsmul _ hnn.1) (len_fsmul _ hm.1), fval_fsmul, fval_fsmul] at h0
      rw [N_eq HK P.nb hf, hKps, N0v, dot_vec, dot_vec, ← hm.2, ← hnn.2]
      have : (0 : ℝ) < cK.dn := by exact_mod_cast HK.dn
      have : (0 : ℝ) < P.dn0 := by exact_mod_cast hd.dn0
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast at h0
      linarith)
  have hPT := hPT_of hcT hTps hTv hTdv hTn hTdn (D_one hcT hToff)
  have hb : BracketG P.sqb (maskOf P.ps) ((2 : ℝ) ^ P.sqk) := by
    have := bracket_of_sqbOk hsqb; rwa [hmask] at this
  have hKb : (0 : ℝ) < 2 ^ P.sqk := by positivity
  intro R hR t S h
  obtain ⟨Q, hQ, ⟨t', hQLP⟩, hmax⟩ := Orbit.max_rep hR h
  exact ⟨Q, hQ, ⟨t', hQLP⟩, far_mainCL hb hKb hwf hd hdg hdk hqa hTr hrden hbnd hgrp
    hfar hsb hPT hN0 hball hQ hQLP hmax⟩

end

#assert_std_axioms PackLean.RD2.CaFarOnlyL.far_onlyCL

end PackLean.RD2.CaFarOnlyL
