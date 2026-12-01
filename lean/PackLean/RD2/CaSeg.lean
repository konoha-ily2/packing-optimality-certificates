import PackLean.RD2.CaCore
import PackLean.D16.KernelSeg

/-!
# RD2 stage 1 (2026-11-28): cutting the Ca far walk into segments (as `D16.KSegR`)

Written by hand (Claude, Opus 5.5). The whole walk in one `decide +kernel` was stopped by the memory guard
(private 36.8 GB after 32 min); each segment theorem says "from the state s, steps i to j − 1 give the state t"
with a Boolean `cstEq`, and `cseg` / `cfin` join them (standard axioms only).
-/

namespace PackLean.RD2
open PackLean.D28 (RBox)
open PackLean.D16

def cstEq (a b : CState) : Bool :=
  a.ok == b.ok && a.nA == b.nA && a.nD == b.nD &&
  a.stack.length == b.stack.length && (a.stack.zip b.stack).all (fun p => KSeg.boxEq p.1 p.2)

theorem cstEq_eq {a b : CState} (h : cstEq a b = true) : a = b := by
  cases a; cases b
  simp only [cstEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [KSeg.listEq h4 h5]; subst h1 h2 h3; rfl

/-- from the state s, the steps i to j − 1 of toks -/
def crun (P : Prob) (qa : Nat) (sb : Int × Nat) (toks : List CTok) (s : CState) (i j : Nat) : CState :=
  ((toks.drop i).take (j - i)).foldl (cstep P qa sb) s

theorem cseg {P : Prob} {qa : Nat} {sb : Int × Nat} {toks : List CTok} {s t : CState} {i j : Nat} (hij : i ≤ j)
    (h : cstEq (crun P qa sb toks s i j) t = true) :
    (toks.drop i).foldl (cstep P qa sb) s = (toks.drop j).foldl (cstep P qa sb) t := by
  rw [← cstEq_eq h, crun, ← List.foldl_append]
  have e : toks.drop j = (toks.drop i).drop (j - i) := by
    rw [List.drop_drop]; congr 1; omega
  rw [e, List.take_append_drop]

theorem cfin {P : Prob} {qa : Nat} {sb : Int × Nat} {toks : List CTok} {s : CState} {j : Nat}
    (h : toks.length ≤ j) : (toks.drop j).foldl (cstep P qa sb) s = s := by
  rw [List.drop_eq_nil_of_le h]; rfl

end PackLean.RD2
