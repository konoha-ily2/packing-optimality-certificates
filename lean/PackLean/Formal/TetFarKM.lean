import PackLean.Formal.TetCover
import PackLean.Formal.TetFarKDS
import PackLean.RD2.MixPackSound
import PackLean.D28.CoreM
import PackLean.AxiomAudit

/-!
# RD2c stage 4: the far certificate with mixed leaves (rule Ca), 2026-12-02

Written by hand (Claude, Opus 5.5). Design: `plan/RD2_leaf_rules.md` §17.5, §21.4, §24.5, §25.

The R tree of `D28.CoreM` has the tokens of `D28.Core` plus a mixed leaf `.M sl`, checked by
`MixCore.mixOk` (a Mathlib-free copy of `RD2.MixFast.Pack2.mixOk`, so that the segment modules
import only `D28.Core`), and the D leaves are looked up in the shared table of RD2s stage 3.

* §1 `mixOk_eq`: the copy computes the same Boolean as `Pack2.mixOk`.
* §2 `GoodM`, `run_coverM`, `rtree_coverM`: tree soundness (as `TetCover.run_cover`), with the
  extra case "`Pack2.mixOk` passes".
* §3 `box_lowM`, `far_certM`: as `TetCover.box_low` and `TetCover.far_cert`; the mixed case uses
  `MixPackSound.pack_accept_low`.  The conclusion is the same `TetCert (VV P) nv (c0r P)`.
* §4 segments (`KSeg`) for `wsegOkM`, as `TetFarKD`.

`TetCover`, `TetFarKD(S)`, `MixPackSound` are used unchanged.
-/

namespace PackLean.Formal.TetFarKM

open PackLean.D28 (FE RBox rboxWf rboxQ rotQ split3 nth Prob NBox nboxWf Tok leafOk WState rRoots
  mirror NTok ntreeOk farLb discLb nInsideL rInsideL rotsOk DTab dTabOk dTabHas TokM leafOkM wstepM
  wsegOkM rtreeRunM PairM pairOkM mixB mixQA wInit)
open PackLean.Formal PackLean.Formal.PolyLP PackLean.Formal.QuadSem PackLean.Formal.TetFar
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.PolySemG (BracketG maskOf)
open PackLean.Formal.TetSep (bT)
open PackLean.Formal.TetReduction (Low TetCert MaxRep Krot)
open PackLean.Formal.CoverTreeG (InBox split3_cover)
open PackLean.Formal.TetCover (Good leaf_good InN corners ntree_cover nbox_param box_entries HLoc
  FarConsts mu_max)
open PackLean.Formal.KSeg

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ## 1. The Mathlib-free copy computes `Pack2.mixOk` -/

section Copy

open PackLean.RD2 PackLean.D28

theorem zw3_eq (f : ℤ → ℤ → ℤ → ℤ) :
    ∀ a b c : List ℤ, MixCore.zw3 f a b c = List.zipWith3 f a b c
  | [], _, _ => by simp [MixCore.zw3, List.zipWith3]
  | _ :: _, [], _ => by simp [MixCore.zw3, List.zipWith3]
  | _ :: _, _ :: _, [] => by simp [MixCore.zw3, List.zipWith3]
  | x :: xs, y :: ys, z :: zs => by
    simp only [MixCore.zw3, List.zipWith3]; rw [zw3_eq f xs ys zs]

theorem ofDigits_eq (b : ℕ) : ∀ l : List ℕ, MixCore.ofDigitsC b l = Nat.ofDigits b l
  | [] => rfl
  | h :: t => by rw [MixCore.ofDigitsC, Nat.ofDigits_cons, ofDigits_eq b t]

theorem sum_range_list (m : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range m, f k = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem slotOk_eq : MixCore.slotOk = TetMix.slotOk := by
  funext m qa nv as
  simp only [MixCore.slotOk, TetMix.slotOk, sum_range_list, Int.natCast_natAbs]

theorem qlin_eq : MixCore.qlin = MixFast.qlin := by
  funext a b c q1 q2 q3
  simp only [MixCore.qlin, MixFast.qlin, zw3_eq]

theorem Mn_eq : MixCore.Mn = MixFast.Mn := by
  funext P nb rb j
  simp only [MixCore.Mn, MixFast.Mn, qlin_eq]; rfl

theorem Mf_eq : MixCore.Mf = MixFast.Mf := by
  funext P nb rb f j
  simp only [MixCore.Mf, MixFast.Mf, qlin_eq]; rfl

theorem pairs_eq : MixCore.pairs = MixFast.pairs := by
  funext P nb rb sl
  simp only [MixCore.pairs, MixFast.pairs, Mn_eq, Mf_eq]; rfl

theorem bias_eq : MixCore.bias = MixFast.Pack2.bias := by
  funext B
  simp only [MixCore.bias, MixFast.Pack2.bias, ofDigits_eq]

theorem blkP_eq : MixCore.blkP = MixFast.Pack2.blkP := by
  funext B e c X
  simp only [MixCore.blkP, MixFast.Pack2.blkP, bias_eq]; rfl

theorem allT_eq : MixCore.allT = MixFast.Pack2.allT := by
  funext B P nb rb qa sl
  simp only [MixCore.allT, MixFast.Pack2.allT, MixCore.pairs2, MixFast.Pack2.pairs2, pairs_eq]; rfl

theorem fastPoly_eq : MixCore.fastPoly = MixFast.Pack2.fastPoly := by
  funext B P nb rb qa sl
  simp only [MixCore.fastPoly, MixFast.Pack2.fastPoly, allT_eq, blkP_eq]; rfl

theorem mixLb_eq : MixCore.mixLb = MixFast.Pack2.mixLb := by
  funext B P nb rb qa sl
  simp only [MixCore.mixLb, MixFast.Pack2.mixLb, fastPoly_eq]

theorem bndOk_eq : MixCore.bndOk = MixFast.Pack2.bndOk := by
  funext B P nb rb qa sl
  simp only [MixCore.bndOk, MixFast.Pack2.bndOk, pairs_eq]; rfl

/-- **The copy is the packed check.** -/
theorem mixOk_eq : MixCore.mixOk = MixFast.Pack2.mixOk := by
  funext B P nb rb qa sl
  simp only [MixCore.mixOk, MixFast.Pack2.mixOk, slotOk_eq, bndOk_eq, mixLb_eq]

end Copy

noncomputable section

/-! ## 2. The R tree with mixed leaves -/

/-- What a leaf certifies: a leaf of `TetCover.Good`, or a passing mixed check. -/
def GoodM (P : Prob) (nb : NBox) (inL : Bool) (b : RBox) : Prop :=
  Good P nb inL b ∨ (rboxWf b = true ∧ ∃ sl, PackLean.RD2.MixFast.Pack2.mixOk mixB P nb b mixQA sl = true)

theorem leaf_goodM {P : Prob} {tab : DTab} (htab : dTabOk P tab = true) (nb : NBox) (inL : Bool)
    (b : RBox) (t : TokM) (ht : t ≠ .split) (hw : rboxWf b = true)
    (hl : leafOkM P tab nb inL b t = true) : GoodM P nb inL b := by
  cases t with
  | split => exact absurd rfl ht
  | L => exact Or.inl (leaf_good P nb inL b .L (by simp) hw hl)
  | D m =>
    exact Or.inl (leaf_good P nb inL b (.D m) (by simp) hw
      (PackLean.Formal.TetFarKDS.leafOk_of_has htab hl))
  | A v0 f0 f1 f2 f3 => exact Or.inl (leaf_good P nb inL b (.A v0 f0 f1 f2 f3) (by simp) hw hl)
  | M sl =>
    refine Or.inr ⟨hw, sl, ?_⟩
    simp only [leafOkM] at hl
    rw [← mixOk_eq]; exact hl

theorem wstepM_ok_false (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) (s : WState) (t : TokM)
    (h : s.ok = false) : (wstepM P tab nb inL s t).ok = false := by
  rcases hst : s.stack with _ | ⟨b, rest⟩ <;> cases t <;> simp [wstepM, hst, h]

theorem foldlM_ok_false (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) :
    ∀ (toks : List TokM) (s : WState), s.ok = false →
      (toks.foldl (wstepM P tab nb inL) s).ok = false := by
  intro toks
  induction toks with
  | nil => intro s h; simpa using h
  | cons t toks ih => intro s h; exact ih _ (wstepM_ok_false P tab nb inL s t h)

/-- A leaf step: the state checks the leaf and pops it. -/
theorem wstepM_leaf (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) (s : WState) (t : TokM)
    (ht : t ≠ .split) {b : RBox} {rest : List RBox} (hs : s.stack = b :: rest) :
    (wstepM P tab nb inL s t).ok = (s.ok && rboxWf b && leafOkM P tab nb inL b t) ∧
      (wstepM P tab nb inL s t).stack = rest := by
  cases t with
  | split => exact absurd rfl ht
  | _ => simp [wstepM, hs]

/-- **Tree soundness** (as `TetCover.run_cover`). -/
theorem run_coverM {P : Prob} {tab : DTab} (htab : dTabOk P tab = true) (nb : NBox) (inL : Bool) :
    ∀ (toks : List TokM) (s : WState), (toks.foldl (wstepM P tab nb inL) s).ok = true →
      (toks.foldl (wstepM P tab nb inL) s).stack = [] →
      ∀ ch y, (∃ B ∈ s.stack, InBox B ch y) → ∃ B, GoodM P nb inL B ∧ InBox B ch y := by
  intro toks
  induction toks with
  | nil =>
    intro s _ hst ch y ⟨B, hB, _⟩
    simp only [List.foldl_nil] at hst
    rw [hst] at hB; simp at hB
  | cons t toks ih =>
    intro s hok hst ch y ⟨B, hB, hz⟩
    rw [List.foldl_cons] at hok hst
    have hok' : (wstepM P tab nb inL s t).ok = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [foldlM_ok_false P tab nb inL toks _ hc] at hok
      exact Bool.false_ne_true hok
    rcases hs : s.stack with _ | ⟨b, rest⟩
    · rw [hs] at hB; simp at hB
    · rw [hs] at hB
      by_cases ht : t = .split
      · subst ht
        have hs' : (wstepM P tab nb inL s .split).stack = (split3 b).1 :: (split3 b).2 :: rest := by
          simp [wstepM, hs]
        rcases List.mem_cons.1 hB with rfl | hBr
        · refine ih _ hok hst ch y ?_
          rw [hs']
          rcases split3_cover B ch y hz with h | h
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
        · exact ih _ hok hst ch y ⟨B, by rw [hs']; simp [hBr], hz⟩
      · obtain ⟨hko, hks⟩ := wstepM_leaf P tab nb inL s t ht hs
        rcases List.mem_cons.1 hB with rfl | hBr
        · rw [hko, Bool.and_eq_true, Bool.and_eq_true] at hok'
          exact ⟨B, leaf_goodM htab nb inL B t ht hok'.1.2 hok'.2, hz⟩
        · exact ih _ hok hst ch y ⟨B, by rw [hks]; exact hBr, hz⟩

/-- **The R tree of a direction box** (as `TetCover.rtree_cover`). -/
theorem rtree_coverM {P : Prob} {tab : DTab} (htab : dTabOk P tab = true) (nb : NBox)
    (toks : List TokM) (h : (rtreeRunM P tab nb toks).ok = true) :
    nboxWf nb = true ∧ ∀ (ch : ℕ), ch < 4 → ∀ (y : Fin 3 → ℝ), (∀ i, |y i| ≤ (P.rden : ℝ)) →
      ∃ B, GoodM P nb (nInsideL P nb) B ∧ InBox B ch y := by
  simp only [rtreeRunM, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun ch hch y hy => ?_⟩
  · by_contra hc
    rw [Bool.not_eq_true] at hc
    rw [foldlM_ok_false P tab nb _ toks _ hc] at h1
    exact Bool.false_ne_true h1
  refine run_coverM htab nb _ toks _ h1 h2 ch y ⟨⟨ch, -P.rden, -P.rden, -P.rden, P.rden, P.rden, P.rden⟩,
    ?_, ?_⟩
  · simp only [rRoots, List.mem_map, List.mem_range]; exact ⟨ch, hch, rfl⟩
  · refine ⟨rfl, fun i => ?_⟩
    have h0 := abs_le.1 (hy 0); have h1 := abs_le.1 (hy 1); have h2 := abs_le.1 (hy 2)
    fin_cases i <;> simp [bLo, bHi] <;> constructor <;> linarith

/-! ## 3. One direction box and the far certificate -/

/-- **One direction box** (as `TetCover.box_low`, with the mixed case). -/
theorem box_lowM {P : Prob} (hc : FarConsts P) (hloc : HLoc P) {tab : DTab}
    (htab : dTabOk P tab = true) {nb : NBox} {toks : List TokM}
    (hrun : (rtreeRunM P tab nb toks).ok = true) {sx sy : ℝ} (hsx : |sx| ≤ 1) (hsy : |sy| ≤ 1)
    (hxy1 : -(nx nb sx / P.nden) ≤ ny nb sy / P.nden) (hxy2 : ny nb sy / P.nden ≤ nx nb sx / P.nden)
    (hx1 : nx nb sx / P.nden ≤ 1) {R : M3} (hR : R ∈ SO3)
    (hmax : MaxRep (VV P) P.verts.length R) :
    Low (VV P) P.verts.length (c0r P) !₂[nx nb sx / P.nden, ny nb sy / P.nden, 1] R
      ((nb.knum : ℝ) / nb.kden + betar P * (ny nb sy / P.nden)) := by
  have hwf := hc.wf
  have hb := bracket_of_sqbOk hwf hc.sqb
  have hK : (0 : ℝ) < 2 ^ P.sqk := by positivity
  obtain ⟨hnw, hcov⟩ := rtree_coverM htab nb toks hrun
  have hden : (0 : ℝ) < P.rden := by exact_mod_cast hwf.rden
  obtain ⟨ch, hch, u, hcu⟩ := Charts.charts_cover hR hden
  obtain ⟨B, hgoodM, hin⟩ := hcov ch hch u (fun i => abs_le.2 ⟨(hcu.1 i).1, (hcu.1 i).2⟩)
  have hkd : 0 < nb.kden := by
    simp only [nboxWf, Bool.and_eq_true, decide_eq_true_eq] at hnw; exact hnw.2
  rcases hgoodM with ⟨hwB, hgood⟩ | ⟨hwB, sl, hmix⟩
  · obtain ⟨s, hs, hsu⟩ := box_param hwB u hin.2
    obtain ⟨Nv, hNv, hN, hent⟩ := box_entries hcu hin.1 hsu
    rcases hgood with ⟨hL, hk0, hrin⟩ | ⟨m, hm, hD⟩ | ⟨v0, f0, f1, f2, f3, h0, h1, h2, h3, h4, hA⟩
    · have hl := hloc nb hnw hL B hwB hrin sx sy hsx hsy R hR u (hin.1 ▸ hcu) (hin.1 ▸ hin)
      rw [hk0]
      simpa using hl
    · exfalso
      have htr := disc_trace hwf hb hK hD hs hNv hent
      obtain ⟨ho, hd, hv⟩ := rots_krot hwf hc.rots hm
      have := hmax _ ⟨ho, hd, hv⟩
      linarith
    · left
      refine ⟨dot !₂[nx nb sx / P.nden, ny nb sy / P.nden, 1] (bT 2), v0, h0, ![f0, f1, f2, f3],
        fun f => ?_, fun f => mu_max hxy1 hxy2 hx1 f, ?_⟩
      · fin_cases f <;> simpa
      · have := accept_low nb hwf hb hK hA hs hsx hsy hkd hNv hent hN
        simpa [dualB] using this
  · obtain ⟨s, hs, hsu⟩ := box_param hwB u hin.2
    obtain ⟨Nv, hNv, hN, hent⟩ := box_entries hcu hin.1 hsu
    have hR' : ∀ i j : Fin 3, qEval (nth (rotQ (rboxQ P.rden B)).1 (3 * i.val + j.val) [])
        (PackLean.RD2.TetMixBox.sR ![sx, sy, s 0, s 1, s 2]) = Nv * R i j := by
      intro i j; rw [PackLean.RD2.MixPackSound.sR_mk]; exact hent i j
    have hN' : qEval (rotQ (rboxQ P.rden B)).2 (PackLean.RD2.TetMixBox.sR ![sx, sy, s 0, s 1, s 2]) = Nv := by
      rw [PackLean.RD2.MixPackSound.sR_mk]; exact hN
    have := PackLean.RD2.MixPackSound.pack_accept_low hwf mixB hR' hN' (by norm_num [mixB]) hb hK hkd
      hmix (PackLean.RD2.MixPackSound.x_abs hsx hsy hs) hNv (fun f => mu_max hxy1 hxy2 hx1 f)
    exact this

/-- **The far certificate with mixed leaves** (as `TetCover.far_cert`). -/
theorem far_certM {P : Prob} (hc : FarConsts P) (hloc : HLoc P) {tab : DTab}
    (htab : dTabOk P tab = true) {ntoks : List NTok} {pairs : List PairM}
    (hn : ntreeOk P.nden ntoks (pairs.map fun p => corners p.nb) = true)
    (hp : ∀ p ∈ pairs, pairOkM P tab p = true) :
    TetCert (VV P) P.verts.length (c0r P) := by
  have hwf := hc.wf
  intro x y hy hyx hx
  have hnd : (0 : ℝ) < P.nden := by exact_mod_cast hwf.nden
  obtain ⟨b, hb, hin⟩ := ntree_cover hn (X := x * P.nden) (Y := y * P.nden)
    (by positivity) (by nlinarith) (by nlinarith)
  obtain ⟨p, hpm, rfl⟩ := List.mem_map.1 hb
  have hpo := hp p hpm
  simp only [pairOkM, Bool.and_eq_true, decide_eq_true_eq] at hpo
  obtain ⟨⟨⟨hkm, hsum⟩, hrA⟩, hrB⟩ := hpo
  obtain ⟨hnwA, _⟩ := rtree_coverM htab _ _ hrA
  obtain ⟨hnwB, _⟩ := rtree_coverM htab _ _ hrB
  obtain ⟨sx, sy, hsx, hsy, hx', hy'⟩ := nbox_param hnwA hin
  have hinB : InN (corners (mirror p.nb p.kmNum p.kmDen)) (x * P.nden) (-(y * P.nden)) := by
    obtain ⟨a1, a2, a3, a4⟩ := hin
    simp only [corners, mirror] at a1 a2 a3 a4 ⊢
    refine ⟨a1, a2, ?_, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨sx', sy', hsx', hsy', hx'', hy''⟩ := nbox_param hnwB hinB
  have ex : nx p.nb sx / P.nden = x := by rw [hx']; field_simp
  have ey : ny p.nb sy / P.nden = y := by rw [hy']; field_simp
  have ex' : nx (mirror p.nb p.kmNum p.kmDen) sx' / P.nden = x := by rw [hx'']; field_simp
  have ey' : ny (mirror p.nb p.kmNum p.kmDen) sy' / P.nden = -y := by rw [hy'']; field_simp
  have hkB : (0 : ℝ) < p.kmDen := by exact_mod_cast hkm
  refine ⟨(p.nb.knum : ℝ) / p.nb.kden + betar P * y, (p.kmNum : ℝ) / p.kmDen + betar P * (-y),
    ?_, fun R hR hmax => ?_, fun R hR hmax => ?_⟩
  · have hkA : (0 : ℝ) < p.nb.kden := by
      simp only [nboxWf, Bool.and_eq_true, decide_eq_true_eq] at hnwA; exact_mod_cast hnwA.2
    have hs' : ((p.nb.knum * p.kmDen + p.kmNum * p.nb.kden : ℤ) : ℝ) = 0 := by exact_mod_cast hsum
    push_cast at hs'
    have : (p.nb.knum : ℝ) / p.nb.kden + p.kmNum / p.kmDen = 0 := by
      field_simp; linarith
    linarith
  · have := box_lowM hc hloc htab hrA hsx hsy (by rw [ex, ey]; linarith) (by rw [ex, ey]; linarith)
      (by rw [ex]; linarith) hR hmax
    rw [ex, ey] at this
    exact this
  · have := box_lowM hc hloc htab hrB hsx' hsy' (by rw [ex', ey']; linarith)
      (by rw [ex', ey']; linarith) (by rw [ex']; linarith) hR hmax
    rw [ex', ey'] at this
    simpa [mirror] using this

end

/-! ## 4. Segments (as `TetFarKD`) -/

abbrev WSegM (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) :
    List RBox → List TokM → List RBox → Prop :=
  SegOk (wstepM P tab nb inL) WState.ok WState.stack wInit

theorem wstepM_mono (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) :
    StepMono (wstepM P tab nb inL) WState.ok := by
  intro s t h
  unfold wstepM at h
  rcases s with ⟨st, ok, a, d, l⟩
  cases st with
  | nil => simp at h
  | cons b rest =>
    cases t <;> simp only [Bool.and_eq_true] at h <;> exact h.1.1

theorem wstepM_keyed (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) :
    StepKeyed (wstepM P tab nb inL) WState.ok WState.stack := by
  intro s s' t h h' he
  rcases s with ⟨st, ok, a, d, l⟩
  rcases s' with ⟨st', ok', a', d', l'⟩
  simp only at h h' he
  subst he h h'
  cases st with
  | nil => simp [wstepM]
  | cons b rest => cases t <;> simp [wstepM]

theorem wInit_ok : InitOk WState.ok WState.stack wInit := fun _ => ⟨rfl, rfl⟩

theorem wsegM_of {P : Prob} {tab : DTab} {nb : NBox} {inL : Bool} {k0 k1 : List RBox}
    {toks : List TokM} (h : wsegOkM P tab nb inL k0 toks k1 = true) : WSegM P tab nb inL k0 toks k1 := by
  simp only [wsegOkM, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem wsegM_append {P : Prob} {tab : DTab} {nb : NBox} {inL : Bool} {a b c : List RBox}
    {t1 t2 : List TokM} (h1 : WSegM P tab nb inL a t1 b) (h2 : WSegM P tab nb inL b t2 c) :
    WSegM P tab nb inL a (t1 ++ t2) c :=
  SegOk.append (wstepM_mono P tab nb inL) (wstepM_keyed P tab nb inL) wInit_ok h1 h2

/-- **One n box from the segments.** -/
theorem rtreeM_of {P : Prob} {tab : DTab} {nb : NBox} {toks : List TokM} (hw : nboxWf nb = true)
    (hseg : WSegM P tab nb (nInsideL P nb) (rRoots P.rden) toks []) :
    (rtreeRunM P tab nb toks).ok = true := by
  unfold rtreeRunM
  obtain ⟨ho, hs⟩ := hseg
  have ho' : (toks.foldl (wstepM P tab nb (nInsideL P nb)) ⟨rRoots P.rden, nboxWf nb, 0, 0, 0⟩).ok = true := by
    rw [hw]; exact ho
  have hs' : (toks.foldl (wstepM P tab nb (nInsideL P nb)) ⟨rRoots P.rden, nboxWf nb, 0, 0, 0⟩).stack = [] := by
    rw [hw]; exact hs
  simp [ho', hs']

/-- **One pair from its two runs.** -/
theorem pairOkM_of {P : Prob} {tab : DTab} {p : PairM}
    (hk : (decide (0 < p.kmDen) && decide (p.nb.knum * p.kmDen + p.kmNum * p.nb.kden = 0)) = true)
    (hN : (rtreeRunM P tab p.nb p.toksN).ok = true)
    (hM : (rtreeRunM P tab (mirror p.nb p.kmNum p.kmDen) p.toksM).ok = true) :
    pairOkM P tab p = true := by
  unfold pairOkM
  simp only [Bool.and_eq_true] at hk ⊢
  exact ⟨⟨hk, hN⟩, hM⟩

end PackLean.Formal.TetFarKM

#assert_std_axioms PackLean.Formal.TetFarKM.far_certM PackLean.Formal.TetFarKM.mixOk_eq
  PackLean.Formal.TetFarKM.wsegM_append PackLean.Formal.TetFarKM.rtreeM_of
