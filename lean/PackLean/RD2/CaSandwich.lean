import PackLean.Formal.SandwichR
import PackLean.RD2.CaSound

/-!
# RD2 stage 2 (2026-11-28): the sandwich theorem for the far run with rule Ca (`cfarRun`)

Written by hand (Claude, Opus 5.5); no third-party review. The same as `Formal.SandwichR` (the reduced far run
`farRunR` of E3e), with the walk `cstep` of `RD2.CaCore` (no `L` leaves) and the accepted leaves of rule Ca
(`caAcceptOk`, soundness `RD2.CaSound.caAccept_G`, `caAccept_bound`). `cfarRun` does not check `sbOk`, so it
is a separate hypothesis, and `qa > 0` too.

* `run_coverC`, `cfarRun_cover`: the leaves of the four trees cover the four charts;
* `far_mainC`, `lower_LPC`: `S ≥ S̄` on the LP from the far region alone;
* `d16_sandwichC`, `d16_sandwich_certC`: `Sandwich.d16_sandwich_cert` for `cfarRun`.
-/

namespace PackLean.RD2.CaSandwich

open PackLean.D28 (FE fadd fsub fsmul fzero fofInt fmul fsign nth vecGet RBox rboxWf QF split3)
open PackLean.D16 (Prob Tok Cand LTok fdot fnn fpos vsmul sqbOk pieceOk containerOk groupOk
  boundsOk upperOk leafOk WState rRoots insideL discLb acceptOk termsOk)
open PackLean.D16.KSegR (redG redOk redBox redP sbOk)
open PackLean.D44 (constsQ claimOk sstarIsSbar)
open PackLean.RD2
open PackLean.RD2.CaSound
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.QuadSem (bLo bHi box_param chq rqList)
open PackLean.Formal.Polytope (dot Cert certOk okParts OkParts hsubv_of_ok interior_of_ok getD_mem)
open PackLean.Formal.LocalG (Ss)
open PackLean.Formal.FarG (box_entries disc_trace group_pair gM kM exists_nth)
open PackLean.Formal.CoverTreeG (InBox split3_cover)
open PackLean.Formal.UpperG (upper_main)
open PackLean.Formal.PolySemG (BracketG maskOf bracket_of_sqbOk)
open PackLean.Formal.D16Bridge (bridgeOk Vs_eq N_eq lenV_nrm hPT_of D_one hball_of horb_of
  pos_of_fpos)
open PackLean.Formal.Sandwich (ConstsQ constsQ_of dens_of claim_spec fits_mono qv)
open PackLean.Formal.SandwichR (chartPt_div cast_div_of_dvd redOk_spec inBox_red sb_le)
open scoped Matrix Pointwise

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ## 1. The box tree of `cstep` -/

/-- A leaf of `cstep`: well formed, and, after dividing by `g = redG`, discarded or accepted by rule Ca for
`redP P sb g`. -/
def GoodC (P : Prob) (qa : ℕ) (sb : ℤ × ℕ) (b : RBox) : Prop :=
  rboxWf b = true ∧ redOk (redG P.rden b) P.rden b = true ∧
    rboxWf (redBox (redG P.rden b) b) = true ∧
    ((∃ m, m < P.pairs.length ∧ discLb (redP P sb (redG P.rden b)) (redBox (redG P.rden b) b) m > 0) ∨
      (∃ mu ts, caAcceptOk (redP P sb (redG P.rden b)) qa (redBox (redG P.rden b) b) mu ts = true))

theorem cstep_ok_false (P : Prob) (qa : ℕ) (sb : ℤ × ℕ) (s : CState) (t : CTok) (h : s.ok = false) :
    (cstep P qa sb s t).ok = false := by
  rcases hst : s.stack with _ | ⟨b, rest⟩ <;> cases t <;> simp [cstep, hst, h]

theorem foldlC_ok_false (P : Prob) (qa : ℕ) (sb : ℤ × ℕ) :
    ∀ (toks : List CTok) (s : CState), s.ok = false → (toks.foldl (cstep P qa sb) s).ok = false := by
  intro toks
  induction toks with
  | nil => intro s h; simpa using h
  | cons t toks ih => intro s h; exact ih _ (cstep_ok_false P qa sb s t h)

/-- **Tree soundness of `cstep`** (as `SandwichR.run_coverR`). -/
theorem run_coverC (P : Prob) (qa : ℕ) (sb : ℤ × ℕ) :
    ∀ (toks : List CTok) (s : CState), (toks.foldl (cstep P qa sb) s).ok = true →
      (toks.foldl (cstep P qa sb) s).stack = [] →
      ∀ ch y, (∃ B ∈ s.stack, InBox B ch y) → ∃ B, GoodC P qa sb B ∧ InBox B ch y := by
  intro toks
  induction toks with
  | nil =>
    intro s _ hst ch y ⟨B, hB, _⟩
    simp only [List.foldl_nil] at hst
    rw [hst] at hB; simp at hB
  | cons t toks ih =>
    intro s hok hst ch y ⟨B, hB, hz⟩
    rw [List.foldl_cons] at hok hst
    have hok' : (cstep P qa sb s t).ok = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [foldlC_ok_false P qa sb toks _ hc] at hok
      exact Bool.false_ne_true hok
    rcases hs : s.stack with _ | ⟨b, rest⟩
    · rw [hs] at hB; simp at hB
    · rw [hs] at hB
      rcases List.mem_cons.1 hB with rfl | hBr
      · cases t with
        | split =>
          have hs' : (cstep P qa sb s .split).stack = (split3 B).1 :: (split3 B).2 :: rest := by
            simp [cstep, hs]
          refine ih _ hok hst ch y ?_
          rw [hs']
          rcases split3_cover B ch y hz with h | h
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
        | D m =>
          have : (cstep P qa sb s (.D m)).ok = (s.ok && rboxWf B && cleafOk P qa sb B (.D m)) := by
            simp [cstep, hs]
          rw [this, Bool.and_eq_true, Bool.and_eq_true] at hok'
          have hl := hok'.2
          simp only [cleafOk, Bool.and_eq_true] at hl
          obtain ⟨⟨⟨hr, hw⟩, hm⟩, hD⟩ := hl
          exact ⟨B, ⟨hok'.1.2, hr, hw, Or.inl ⟨m, of_decide_eq_true hm, of_decide_eq_true hD⟩⟩, hz⟩
        | A mu ts =>
          have : (cstep P qa sb s (.A mu ts)).ok = (s.ok && rboxWf B && cleafOk P qa sb B (.A mu ts)) := by
            simp [cstep, hs]
          rw [this, Bool.and_eq_true, Bool.and_eq_true] at hok'
          have hl := hok'.2
          simp only [cleafOk, Bool.and_eq_true] at hl
          obtain ⟨⟨hr, hw⟩, hA⟩ := hl
          exact ⟨B, ⟨hok'.1.2, hr, hw, Or.inr ⟨mu, ts, hA⟩⟩, hz⟩
      · have hsub : ∀ C ∈ rest, C ∈ (cstep P qa sb s t).stack := by
          intro C hC; cases t <;> simp [cstep, hs, hC]
        exact ih _ hok hst ch y ⟨B, hsub B hBr, hz⟩

/-- **The four chart cubes** for `cfarRun`. -/
theorem cfarRun_cover (P : Prob) (qa : ℕ) (sb : ℤ × ℕ) (toks : List CTok) (h : (cfarRun P qa sb toks).1 = true)
    (ch : ℕ) (hch : ch < 4) (y : Fin 3 → ℝ) (hy : ∀ i, |y i| ≤ (P.rden : ℝ)) :
    ∃ B, GoodC P qa sb B ∧ InBox B ch y := by
  simp only [cfarRun, Bool.and_eq_true, List.isEmpty_iff] at h
  refine run_coverC P qa sb toks _ h.1 h.2 ch y ⟨⟨ch, -P.rden, -P.rden, -P.rden, P.rden, P.rden,
    P.rden⟩, ?_, ?_⟩
  · simp only [rRoots, List.mem_map, List.mem_range]; exact ⟨ch, hch, rfl⟩
  · refine ⟨rfl, fun i => ?_⟩
    have h0 := abs_le.1 (hy 0); have h1 := abs_le.1 (hy 1); have h2 := abs_le.1 (hy 2)
    fin_cases i <;> simp [bLo, bHi] <;> constructor <;> linarith

/-! ## 2. The far region alone gives `S ≥ S̄` -/

/-- `SandwichR.far_mainR` for `cfarRun`. -/
theorem far_mainC {P : Prob} {qa : ℕ} {sb : ℤ × ℕ} {Kb : ℝ} (hb : BracketG P.sqb (maskOf P.ps) Kb)
    (hKb : 0 < Kb)
    (hwf : WF P) (hd : Dens P) (hdg : 0 < P.dg) (hdk : 0 < P.dk) (hqa : 0 < qa)
    (hTr : 0 < Tr P) (hrden : 0 < P.rden) (hbo : boundsOk P = true) (hgrp : groupOk P = true)
    {toks : List CTok} (hfar : (cfarRun P qa sb toks).1 = true) (hsb : sbOk P sb = true)
    (hPT : ∀ x : E3, (∀ j < P.normals.length, dot (NCv P j) x ≤ 1) →
      x ∈ convexHull ℝ (Wv P '' {w | w ∈ P.pv}))
    (hN0 : 0 < dot (N0v P) (N0v P))
    (hball : ∀ u : E3, ∃ l < P.verts.length, 0 ≤ dot u (Vv P l) ∧
      D0r P ^ 2 * dot u u ≤ dot (N0v P) (N0v P) * dot u (Vv P l) ^ 2)
    {R : M3} (hR : R ∈ SO3) {t : E3} {S : ℝ}
    (hLP : polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S)
    (hmax : ∀ g ∈ Orbit.Gset (NCv P) P.normals.length, ∀ k ∈ Orbit.Kset (Vv P) P.verts.length (N0v P),
      g.det * k.det = 1 → (g * R * k).trace ≤ R.trace) :
    Sb P ≤ S := by
  obtain ⟨hsb2, hsbl⟩ := sb_le hd hsb
  by_cases hout : ∃ j < P.normals.length, Tr P < dot (NCv P j) t
  · obtain ⟨j, hj, hjt⟩ := hout
    have hRo : Rᵀ * R = 1 := by
      rw [Matrix.mem_specialOrthogonalGroup_iff] at hR
      exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR.1
    exact outside_bound hwf hd hbo hRo hN0 hball hLP hj hjt
  push Not at hout
  have hden : (0 : ℝ) < P.rden := by exact_mod_cast hrden
  obtain ⟨ch, hch, u, hc⟩ := Charts.charts_cover hR hden
  obtain ⟨B, ⟨_, hr, hwB, hgood⟩, hin⟩ := cfarRun_cover P qa sb toks hfar ch hch u
    (fun i => abs_le.2 ⟨(hc.1 i).1, (hc.1 i).2⟩)
  set g := redG P.rden B with hgdef
  obtain ⟨hg, hgd, h0, h1, h2, h3, h4, h5⟩ := redOk_spec hr
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  set P' := redP P sb g with hP'
  have hc' : Charts.ChartPt R (P'.rden : ℝ) ch (fun i => u i / g) := by
    have e : ((P'.rden : ℤ) : ℝ) = (P.rden : ℝ) / g := cast_div_of_dvd hgr.ne' hgd
    rw [e]; exact chartPt_div hgr hc
  have hin' := inBox_red hg h0 h1 h2 h3 h4 h5 hin
  obtain ⟨s, hs, hsu⟩ := box_param hwB _ hin'.2
  obtain ⟨Nv, hNv, hN, hent⟩ := box_entries (P := P') hc' hin'.1 hsu
  have hwf' : WF P' :=
    ⟨hwf.pos, hwf.nb, hwf.verts, hwf.normals, hwf.n0, hwf.pv, hwf.cverts, hwf.tstar, hwf.gs,
      hwf.ks, hwf.d0, hwf.sstar, hwf.c0⟩
  have hd' : Dens P' := ⟨hd.dn, hd.dv, hd.dn0, hd.dp, hd.d0, hsb2, hd.td⟩
  rcases hgood with ⟨m, hm, hD⟩ | ⟨mu, ts, hA⟩
  · exfalso
    have htr := disc_trace (P := P') hb hKb hwf' hdg hdk hD hs hNv hent
    obtain ⟨hg', hk', hdet⟩ := group_pair hwf hd hdg hdk hgrp hm
    have := hmax _ hg' _ hk' hdet
    unfold gM kM at this
    simp only [hP', redP] at htr
    linarith
  · have hG := caAccept_G (P := P') hb hKb hwf' hd' hA hs hNv hent hN
    have hts : ctermsOk P' qa mu ts = true := by
      simp only [caAcceptOk, Bool.and_eq_true] at hA; exact hA.1
    have hS' : Sb P' ≤ S := caAccept_bound (P := P') hs hG hts hqa hTr hPT hLP hout
    exact (hsbl g).trans hS'

/-- **`S ≥ S̄` on the LP, far region only** (`SandwichR.lower_LPR` for `cfarRun`). -/
theorem lower_LPC {P : Prob} {qa : ℕ} {sb : ℤ × ℕ} {sbarS : ℤ × ℕ} {sup : QF} {supRat : ℤ × ℕ}
    (hc : ConstsQ P sbarS sup supRat) (hwf : WF P) (hmask : P.maskp = maskOf P.ps)
    (hqa : 0 < qa) {toks : List CTok} (hfar : (cfarRun P qa sb toks).1 = true) (hsb : sbOk P sb = true)
    (hPT : ∀ x : E3, (∀ j < P.normals.length, dot (NCv P j) x ≤ 1) →
      x ∈ convexHull ℝ (Wv P '' {w | w ∈ P.pv}))
    (hN0 : 0 < dot (N0v P) (N0v P))
    (hball : ∀ u : E3, ∃ l < P.verts.length, 0 ≤ dot u (Vv P l) ∧
      D0r P ^ 2 * dot u u ≤ dot (N0v P) (N0v P) * dot u (Vv P l) ^ 2) :
    ∀ R ∈ SO3, ∀ (t : E3) (S : ℝ),
      polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S → Sb P ≤ S := by
  intro R hR t S h
  have hd := dens_of hc
  have hb : BracketG P.sqb (maskOf P.ps) ((2 : ℝ) ^ P.sqk) := by
    have := bracket_of_sqbOk hc.sqb; rwa [hmask] at this
  have hKb : (0 : ℝ) < 2 ^ P.sqk := by positivity
  have htr : 0 < Tr P := by
    obtain ⟨_, htd, htn, _⟩ := D16Main.bnd_parts hc.bnd
    unfold Tr
    have : (0 : ℝ) < P.tt.1 := by exact_mod_cast htn
    have : (0 : ℝ) < P.tt.2 := by exact_mod_cast htd
    positivity
  obtain ⟨Q, hQ, ⟨t', hQLP⟩, hmax⟩ := Orbit.max_rep hR h
  exact far_mainC hb hKb hwf hd hc.dg hc.dk hqa htr hc.rden hc.bnd hc.grp hfar hsb hPT hN0 hball
    hQ hQLP hmax

/-! ## 3. The sandwich -/

/-- `SandwichR.d16_sandwichR` for `cfarRun`. -/
theorem d16_sandwichC {P : Prob} {qa : ℕ} {sb : ℤ × ℕ} {sbarS : ℤ × ℕ} {sup : QF} {supRat : ℤ × ℕ}
    (hco : constsQ P sbarS sup supRat = true) (hwfo : wfOk P = true)
    (hsl : Len P.ps sup.num) (hsp : fpos P.ps sup.num = true)
    (hmask : P.maskp = maskOf P.ps) (hqa : 0 < qa)
    {toks : List CTok} (hfar : (cfarRun P qa sb toks).1 = true) (hsb : sbOk P sb = true)
    (hPT : ∀ x : E3, (∀ j < P.normals.length, dot (NCv P j) x ≤ 1) →
      x ∈ convexHull ℝ (Wv P '' {w | w ∈ P.pv}))
    (hN0 : 0 < dot (N0v P) (N0v P))
    (hball : ∀ u : E3, ∃ l < P.verts.length, 0 ≤ dot u (Vv P l) ∧
      D0r P ^ 2 * dot u u ≤ dot (N0v P) (N0v P) * dot u (Vv P l) ^ 2)
    {NK : ℕ → E3} {mk : ℕ}
    (hint : ∀ y : E3, (∀ f < mk, dot (NK f) y < D0r P) →
      y ∈ interior (convexHull ℝ (Vv P '' {l | l < P.verts.length})))
    (horb : ∀ f < mk, ∃ h ∈ SO3, (∀ l < P.verts.length, ∃ l' < P.verts.length,
      mv h (Vv P l) = Vv P l') ∧ mv h (N0v P) = NK f)
    {K C KV : Set E3} (hK : K = convexHull ℝ KV) {A : M3} (hA : A ∈ SO3)
    (hAV : ∀ x ∈ KV, ∃ l < P.verts.length, mv A x = Vv P l)
    (hVA : ∀ l < P.verts.length, mv Aᵀ (Vv P l) ∈ KV)
    {σ : ℝ} (hσ : 0 < σ)
    (hCin : ∀ y ∈ C, ∀ j < P.normals.length, dot (NCv P j) y ≤ σ)
    (hCout : ∀ y : E3, (∀ j < P.normals.length, dot (NCv P j) y ≤ σ) → y ∈ C)
    (hσc : σ = qv P.ps P.c0)
    {a b : ℝ} (ha : a ≤ (sbarS.1 : ℝ) / sbarS.2) (hb : (supRat.1 : ℝ) / supRat.2 ≤ b) :
    EdgeBetween K C 2 a b := by
  have hc := constsQ_of hco
  have hwf := wf_of_ok hwfo
  have hd := dens_of hc
  obtain ⟨hsb', _, _, _⟩ := D16Main.bnd_parts hc.bnd
  obtain ⟨hcl1, hcl2, _, hsd⟩ := claim_spec hwf (by exact_mod_cast hsb') hsl hc.claim
  rw [← hσc] at hcl1 hcl2
  refine ⟨fun s hs0 hfit => ?_, ?_⟩
  · -- lower
    have hlow := poly_lower_of_LP (K := convexHull ℝ (Vv P '' {l | l < P.verts.length}))
      (fun l hl => subset_convexHull ℝ _ ⟨l, hl, rfl⟩) hint hCin horb
      (lower_LPC hc hwf hmask hqa hfar hsb hPT hN0 hball) hs0
      (D16Main.fits_rot hK hA hAV hVA hfit)
    have : σ * a ≤ σ * s := by nlinarith
    exact le_of_mul_le_mul_left this hσ
  · -- upper
    have hwf' : WF { P with sstar := sup } :=
      ⟨hwf.pos, hwf.nb, hwf.verts, hwf.normals, hwf.n0, hwf.pv, hwf.cverts, hwf.tstar, hwf.gs,
        hwf.ks, hwf.d0, hsl, hwf.c0⟩
    have hd' : Dens { P with sstar := sup } := ⟨hd.dn, hd.dv, hd.dn0, hd.dp, hd.d0, hd.sd, hd.td⟩
    have hS' : 0 < Ss { P with sstar := sup } := by
      unfold Ss
      have h1 := pos_of_fpos hwf.pos hsl hsp
      have h2 : (0 : ℝ) < sup.den := by exact_mod_cast hsd
      exact div_pos h1 h2
    have hup := upper_main hwf' hd' hc.dt hsd hc.up hK hA hAV (D16Main.hsym_of (P := { P with sstar := sup }) hwf' hc.piece) hσ hS'
      hCout hN0
    refine fits_mono hσ hCin hCout (div_pos hS' hσ) ?_ hup
    have : Ss { P with sstar := sup } = qv P.ps sup := rfl
    rw [this, div_le_iff₀ hσ]
    nlinarith

/-- **`SandwichR.d16_sandwich_certR` for `cfarRun`**: the far region checked with rule Ca. -/
theorem d16_sandwich_certC {P : Prob} {qa : ℕ} {sb : ℤ × ℕ} {cK cT : Cert} {hs : List (List (List FE))}
    {dh : ℕ} {sbarS : ℤ × ℕ} {sup : QF} {supRat : ℤ × ℕ}
    (hco : constsQ P sbarS sup supRat = true) (hsl : Len P.ps sup.num)
    (hsp : fpos P.ps sup.num = true) (hqa : 0 < qa)
    {toks : List CTok} (hfar : (cfarRun P qa sb toks).1 = true) (hsb : sbOk P sb = true)
    (hbr : bridgeOk P cK cT hs dh [] = true)
    {K C KV : Set E3} (hK : K = convexHull ℝ KV) {A : M3} (hA : A ∈ SO3)
    (hAV : ∀ x ∈ KV, ∃ l < P.verts.length, mv A x = Vv P l)
    (hVA : ∀ l < P.verts.length, mv Aᵀ (Vv P l) ∈ KV)
    {σ : ℝ} (hσ : 0 < σ)
    (hCin : ∀ y ∈ C, ∀ j < P.normals.length, dot (NCv P j) y ≤ σ)
    (hCout : ∀ y : E3, (∀ j < P.normals.length, dot (NCv P j) y ≤ σ) → y ∈ C)
    (hσc : σ = qv P.ps P.c0)
    {a b : ℝ} (ha : a ≤ (sbarS.1 : ℝ) / sbarS.2) (hb : (supRat.1 : ℝ) / supRat.2 ≤ b) :
    EdgeBetween K C 2 a b := by
  simp only [bridgeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hbr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwfo, hmask⟩, _⟩, hd0p⟩, _⟩, hn0p⟩, _⟩, hcK⟩, hKps⟩, hKv⟩, hKdv⟩,
    hKoff⟩, hKdoff⟩, hKball⟩, horbo⟩, hcT⟩, hTps⟩, hTv⟩, hTdv⟩, hTn⟩, hTdn⟩, hToff⟩ := hbr
  have hc := constsQ_of hco
  have hwf := wf_of_ok hwfo
  have hd := dens_of hc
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
  have hint : ∀ y : E3, (∀ f < cK.normals.length, dot (cK.N f) y < D0r P) →
      y ∈ interior (convexHull ℝ (Vv P '' {l | l < P.verts.length})) := fun y hy => by
    rw [← hKVs]; exact interior_of_ok hcK fun f hf => by rw [hKD]; exact hy f hf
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
  have horb := horb_of hwf hd HK hKps horbo
  have hPT := hPT_of hcT hTps hTv hTdv hTn hTdn (D_one hcT hToff)
  exact d16_sandwichC hco hwfo hsl hsp hmask hqa hfar hsb hPT hN0 hball hint horb hK hA hAV hVA hσ
    hCin hCout hσc ha hb

end

#assert_std_axioms PackLean.RD2.CaSound.lbCubic_le PackLean.RD2.CaSound.caAccept_G
  PackLean.RD2.CaSound.caAccept_bound
  PackLean.RD2.CaSandwich.run_coverC PackLean.RD2.CaSandwich.cfarRun_cover
  PackLean.RD2.CaSandwich.far_mainC PackLean.RD2.CaSandwich.lower_LPC
  PackLean.RD2.CaSandwich.d16_sandwichC PackLean.RD2.CaSandwich.d16_sandwich_certC

end PackLean.RD2.CaSandwich
