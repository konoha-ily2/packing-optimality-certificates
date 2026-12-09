import PackLean.Formal.TetFarKD
import PackLean.D28.CoreS
import PackLean.AxiomAudit

/-!
# RD2s stage 3: the far check of `D28` with a shared table of D leaves (2026-12-01)

`D28.wsegOkS` is `D28.wsegOk` with one change: at a D leaf it looks the (box, rotation) pair up
in a table `tab` instead of computing `discLb`.  The table is checked once (`dTabOk P tab`).
If a segment passes `wsegOkS`, every looked-up pair is in the table, so `wstepS` and `wstep`
give the same state at every step (`foldl_wstepS`), and the segment is a `WSeg` of the
existing chain (`wseg_ofS`).  `rtree_of`, `pairOk_of` and `far_cert` are used unchanged.
Only core Lean.
-/

namespace PackLean.Formal.TetFarKDS

open PackLean.D28 (Prob NBox RBox Tok WState wstep leafOk discLb wInit wsegOk DTab dTabOk dTabHas
  leafOkS wstepS wsegOkS)
open PackLean.Formal.TetFarKD (WSeg)

theorem dTabOk_append {P : Prob} {a b : DTab} (ha : dTabOk P a = true) (hb : dTabOk P b = true) :
    dTabOk P (a ++ b) = true := by
  unfold dTabOk at *
  rw [List.all_append, ha, hb]; rfl

/-- A looked-up D leaf passes `leafOk`. -/
theorem leafOk_of_has {P : Prob} {tab : DTab} (htab : dTabOk P tab = true) {nb : NBox} {inL : Bool}
    {rb : RBox} {m : Nat} (h : dTabHas tab rb m = true) : leafOk P nb inL rb (.D m) = true := by
  unfold dTabHas at h
  rw [List.any_eq_true] at h
  obtain ⟨e, he, hm⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  obtain ⟨hm1, hm2⟩ := hm
  unfold dTabOk at htab
  rw [List.all_eq_true] at htab
  have := htab e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  subst hm1 hm2
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq]
  exact this

/-- `leafOkS` passing implies `leafOk` passing (and they agree). -/
theorem leafOkS_eq {P : Prob} {tab : DTab} (htab : dTabOk P tab = true) {nb : NBox} {inL : Bool}
    {rb : RBox} {t : Tok} (h : leafOkS P tab nb inL rb t = true) :
    leafOk P nb inL rb t = leafOkS P tab nb inL rb t := by
  cases t with
  | D m =>
    simp only [leafOkS] at h ⊢
    rw [h, leafOk_of_has htab h]
  | _ => rfl

theorem wstepS_mono (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) (s : WState) (t : Tok)
    (h : (wstepS P tab nb inL s t).ok = true) : s.ok = true := by
  unfold wstepS at h
  rcases s with ⟨st, ok, a, d, l⟩
  cases st with
  | nil => simp at h
  | cons b rest =>
    cases t <;> simp only [Bool.and_eq_true] at h
    · exact h.1.1
    all_goals exact h.1.1

/-- One step: if the table step passes, it equals the original step. -/
theorem wstepS_eq {P : Prob} {tab : DTab} (htab : dTabOk P tab = true) (nb : NBox) (inL : Bool)
    (s : WState) (t : Tok) (h : (wstepS P tab nb inL s t).ok = true) :
    wstep P nb inL s t = wstepS P tab nb inL s t := by
  rcases s with ⟨st, ok, a, d, l⟩
  cases st with
  | nil => rfl
  | cons b rest =>
    cases t with
    | split => rfl
    | L =>
      simp only [wstepS, Bool.and_eq_true] at h
      simp only [wstep, wstepS, leafOkS_eq htab h.2]
    | D m =>
      simp only [wstepS, Bool.and_eq_true] at h
      simp only [wstep, wstepS, leafOkS_eq htab h.2]
    | A v0 f0 f1 f2 f3 =>
      simp only [wstepS, Bool.and_eq_true] at h
      simp only [wstep, wstepS, leafOkS_eq htab h.2]

theorem foldl_wstepS_mono (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) :
    ∀ (ts : List Tok) (s : WState), (ts.foldl (wstepS P tab nb inL) s).ok = true → s.ok = true
  | [], _, h => h
  | t :: ts, s, h => wstepS_mono P tab nb inL s t (foldl_wstepS_mono P tab nb inL ts _ h)

/-- **The tracing lemma.** A passing fold with the table is the original fold. -/
theorem foldl_wstepS {P : Prob} {tab : DTab} (htab : dTabOk P tab = true) (nb : NBox) (inL : Bool) :
    ∀ (ts : List Tok) (s : WState), (ts.foldl (wstepS P tab nb inL) s).ok = true →
      ts.foldl (wstep P nb inL) s = ts.foldl (wstepS P tab nb inL) s
  | [], _, _ => rfl
  | t :: ts, s, h => by
    simp only [List.foldl_cons] at h ⊢
    have h1 : (wstepS P tab nb inL s t).ok = true := foldl_wstepS_mono P tab nb inL ts _ h
    rw [wstepS_eq htab nb inL s t h1]
    exact foldl_wstepS htab nb inL ts _ h

/-- **A table segment is a segment of the existing chain.** -/
theorem wseg_ofS {P : Prob} {tab : DTab} (htab : dTabOk P tab = true) {nb : NBox} {inL : Bool}
    {k0 k1 : List RBox} {toks : List Tok} (h : wsegOkS P tab nb inL k0 toks k1 = true) :
    WSeg P nb inL k0 toks k1 := by
  simp only [wsegOkS, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := foldl_wstepS htab nb inL toks (wInit k0) h.1
  refine ⟨?_, ?_⟩
  · show (toks.foldl (wstep P nb inL) (wInit k0)).ok = true
    rw [he]; exact h.1
  · show (toks.foldl (wstep P nb inL) (wInit k0)).stack = k1
    rw [he]; exact h.2

/-- **One n box from table segments.** -/
theorem wsegS_to_wseg {P : Prob} {tab : DTab} (htab : dTabOk P tab = true) {nb : NBox} {inL : Bool}
    {k0 k1 : List RBox} {toks : List Tok} (h : wsegOkS P tab nb inL k0 toks k1 = true) :
    wsegOk P nb inL k0 toks k1 = true := by
  have := wseg_ofS htab h
  simp only [wsegOk, Bool.and_eq_true, decide_eq_true_eq]
  exact this

end PackLean.Formal.TetFarKDS

#assert_std_axioms PackLean.Formal.TetFarKDS.wseg_ofS PackLean.Formal.TetFarKDS.wsegS_to_wseg
