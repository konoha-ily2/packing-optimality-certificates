import PackLean.A9q.LocalXCore
import PackLean.D45DT.KSegL

/-!
# A9q stage 4: the local lemma of way X in the kernel, cut into segments

Design: `plan/A9q_dodintet_eq_design.md` §10.  As `PackLean.D45DT.KSegL` (E3g3, way Y), for the mid point and radius
form `lcharM` of `A9q/LocalXCore.lean`:

* `tubeRunM`: a whole tube in the mid point and radius form (the statement checked in the kernel);
* the step `lcharM c` fits `Formal/KSeg.lean` with the flag and key of `D45DT.KL` (`lOk`, `lKey`, `lInit`):
  `mStepMono`, `mStepKeyed`;
* `segChkM` (the decidable form of a segment), `segM_append`, `faceRunM_of`, `tubeRunM_of`.

The split candidates and their mid point and radius forms are passed as data checked once per tube
(`tubeCands … = some cs`, `candsM P cs = cm`), so the segment theorems do not recompute them.  No Mathlib.
-/

namespace PackLean.A9q.LocalX

open PackLean.D28 (FE Mono Poly nth)
open PackLean.D45DT (LB LS toD lroots)
open PackLean.D45DT.KL (LKey lOk lKey lInit)
open PackLean.Formal.KSeg

/-- `DecidableEq` of the optional candidate list is not found by instance search, so the equality
  `tubeCands … = some cs` is checked as two Bools (`isSome` and `getD`) -/
theorem eq_some_of_getD {α : Type} {o : Option α} {a d : α} (h1 : o.isSome = true) (h2 : o.getD d = a) :
    o = some a := by
  cases o <;> simp_all

/-- a whole tube (8 root faces in the Python order), mid point and radius form -/
def tubeRunM (P : PrmX) (t : TubeX) (cands : List (List Nat)) (D : Int) (faces : List (List Char)) :
    Bool × List Nat :=
  match tubeCands P t cands with
  | none => (false, [])
  | some cs =>
    let res := (List.range faces.length).map (fun fi => faceRunM P t cs D fi (nth faces fi []))
    (faces.length == 8 && res.all (·.1), res.map (·.2))

theorem mStepMono (c : LCtxM) : StepMono (lcharM c) lOk := by
  intro s t h
  unfold lOk lcharM lleafM at *
  split at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Bool.and_eq_true] at h
        exact h.1.1.1.1.1
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · exact h
    · split at h
      · exact h
      · simp at h

theorem mStepKeyed (c : LCtxM) : StepKeyed (lcharM c) lOk lKey := by
  intro s s' t h h' hk
  cases s; cases s'
  simp only [lOk, lKey, Prod.mk.injEq] at h h' hk
  obtain ⟨h1, h2, h3⟩ := hk
  subst h h' h1 h2 h3
  exact ⟨rfl, rfl⟩

/-- the check of a segment (the decidable form of `SegOk`) -/
def segChkM (c : LCtxM) (k : LKey) (ts : List Char) (k' : LKey) : Bool :=
  let s := ts.foldl (lcharM c) (lInit k)
  s.ok && decide (lKey s = k')

theorem segOkM_of {c : LCtxM} {k : LKey} {ts : List Char} {k' : LKey}
    (h : segChkM c k ts k' = true) : SegOk (lcharM c) lOk lKey lInit k ts k' := by
  unfold segChkM at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem segM_append {c : LCtxM} {a b d : LKey} {t1 t2 : List Char}
    (h1 : SegOk (lcharM c) lOk lKey lInit a t1 b) (h2 : SegOk (lcharM c) lOk lKey lInit b t2 d) :
    SegOk (lcharM c) lOk lKey lInit a (t1 ++ t2) d :=
  SegOk.append (mStepMono c) (PackLean.A9q.LocalX.mStepKeyed c) PackLean.D45DT.KL.lInitOk h1 h2

/-- one root face from its segments -/
theorem faceRunM_of {P : PrmX} {t : TubeX} {cs : List (FE × FE × Poly)} {cm : List (FE × FE × Poly × List (Mono × Int))}
    {D ulo uhi r0 : Int} {fi : Nat} {root : LB} {ts : List Char} {n : Nat}
    (hu0 : toD D t.ulo = some ulo) (hu1 : toD D t.uhi = some uhi) (hr : toD D t.r0 = some r0)
    (hcm : candsM P cs = cm) (hh : (decide (ulo < uhi) && decide (0 < r0) && decide (fi < 8)) = true)
    (hroot : nth (lroots D ulo uhi r0) fi ⟨[], []⟩ = root)
    (h : SegOk (lcharM ⟨D, [uhi - ulo, r0, 2 * D, 2 * D, 2 * D, 2 * D], cm⟩) lOk lKey lInit
      ([root], 0, false) ts ([], n, false)) :
    faceRunM P t cs D fi ts = (true, n) := by
  obtain ⟨h1, h2⟩ := h
  unfold faceRunM
  rw [hu0, hu1, hr]
  simp only [lInit] at h1 h2
  unfold lOk at h1
  unfold lKey at h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨e1, e2, e3⟩ := h2
  simp only [Bool.and_eq_true] at hh
  subst hcm hroot
  simp [h1, e1, e2, e3, hh]

/-- the eight root faces of a tube -/
theorem tubeRunM_of {P : PrmX} {t : TubeX} {cands : List (List Nat)} {D : Int} {cs : List (FE × FE × Poly)}
    {f0 f1 f2 f3 f4 f5 f6 f7 : List Char} {a0 a1 a2 a3 a4 a5 a6 a7 : Nat}
    (hc : tubeCands P t cands = some cs)
    (h0 : faceRunM P t cs D 0 f0 = (true, a0)) (h1 : faceRunM P t cs D 1 f1 = (true, a1))
    (h2 : faceRunM P t cs D 2 f2 = (true, a2)) (h3 : faceRunM P t cs D 3 f3 = (true, a3))
    (h4 : faceRunM P t cs D 4 f4 = (true, a4)) (h5 : faceRunM P t cs D 5 f5 = (true, a5))
    (h6 : faceRunM P t cs D 6 f6 = (true, a6)) (h7 : faceRunM P t cs D 7 f7 = (true, a7)) :
    tubeRunM P t cands D [f0, f1, f2, f3, f4, f5, f6, f7] = (true, [a0, a1, a2, a3, a4, a5, a6, a7]) := by
  unfold tubeRunM
  rw [hc]
  simp [List.range, List.range.loop, nth, h0, h1, h2, h3, h4, h5, h6, h7]

end PackLean.A9q.LocalX
