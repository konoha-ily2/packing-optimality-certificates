import PackLean.A15.FarCore
import PackLean.Formal.KSeg

/-!
# A15 stage 2: joining far-region segments (no Mathlib)

Moved from §5 of `FarSound.lean` (2026-12-06). Imported by the segment bundling modules (`A15/K/FarGGG.lean`),
since importing Mathlib pushes the memory peak of one job above 9 GB (design notes §15.1). A copy of `Formal/TetintFarKD.lean`.
-/

namespace PackLean.A15

open PackLean.D40 (Prm RBox NBox Tok WState RatI rRoots nboxWf overlapsN1 wInit)
open PackLean.Formal.KSeg

abbrev WSegX (P : Prm) (CI : List (List Int × List Int)) (side : Nat) (nb : NBox) (kN : RatI) :
    List RBox → List Tok → List RBox → Prop :=
  SegOk (wstepX P CI side nb kN) WState.ok WState.stack wInit

theorem wstepX_mono (P : Prm) (CI : List (List Int × List Int)) (side : Nat) (nb : NBox) (kN : RatI) :
    StepMono (wstepX P CI side nb kN) WState.ok := by
  intro s t h
  unfold wstepX at h
  rcases s with ⟨st, ok, a, d, l⟩
  cases st with
  | nil => simp at h
  | cons b rest =>
    cases t <;> simp only [Bool.and_eq_true] at h
    · exact h.1
    all_goals exact h.1.1

theorem wstepX_keyed (P : Prm) (CI : List (List Int × List Int)) (side : Nat) (nb : NBox) (kN : RatI) :
    StepKeyed (wstepX P CI side nb kN) WState.ok WState.stack := by
  intro s s' t h h' he
  rcases s with ⟨st, ok, a, d, l⟩
  rcases s' with ⟨st', ok', a', d', l'⟩
  simp only at h h' he
  subst he h h'
  cases st with
  | nil => simp [wstepX]
  | cons b rest => cases t <;> simp [wstepX]

theorem wInitX_ok : InitOk WState.ok WState.stack wInit := fun _ => ⟨rfl, rfl⟩

theorem wsegX_of {P : Prm} {CI : List (List Int × List Int)} {side : Nat} {nb : NBox} {kN : RatI}
    {k0 k1 : List RBox} {toks : List Tok} (h : wsegOkX P CI side nb kN k0 toks k1 = true) :
    WSegX P CI side nb kN k0 toks k1 := by
  simp only [wsegOkX, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem wsegX_append {P : Prm} {CI : List (List Int × List Int)} {side : Nat} {nb : NBox} {kN : RatI}
    {a b c : List RBox} {t1 t2 : List Tok} (h1 : WSegX P CI side nb kN a t1 b)
    (h2 : WSegX P CI side nb kN b t2 c) : WSegX P CI side nb kN a (t1 ++ t2) c :=
  SegOk.append (wstepX_mono P CI side nb kN) (wstepX_keyed P CI side nb kN) wInitX_ok h1 h2

/-- **From segments to one n box and one side** (copy of `TetintFarKD.nbRun_of`). -/
theorem nbRunX_of {P : Prm} {CI : List (List Int × List Int)} {nb : NBox} {side : Nat} {kN : RatI}
    {toks : List Tok}
    (hpre : (nboxWf nb && decide (kN.2 > 0) && decide (side < 2) &&
      (kN.1 == 0 || !(overlapsN1 P nb))) = true)
    (hseg : WSegX P CI side nb kN (rRoots P.den) toks []) : (nbRunX P CI nb side kN toks).1 = true := by
  unfold nbRunX
  obtain ⟨ho, hs⟩ := hseg
  simp only
  rw [hpre]
  have ho' : (toks.foldl (wstepX P CI side nb kN) ⟨rRoots P.den, true, 0, 0, 0⟩).ok = true := ho
  have hs' : (toks.foldl (wstepX P CI side nb kN) ⟨rRoots P.den, true, 0, 0, 0⟩).stack = [] := hs
  simp [ho', hs']

end PackLean.A15
