import PackLean.RD2.CaSeg

/-!
# RD2b stage 2 (2026-11-29): the Ca far walk with local boxes `L` (D16 / D30 pairs with an exact `S*`)

Written by hand (Claude, Opus 5.5); no third-party review. The same as `RD2.CaCore.cstep`, with one more leaf
`L` checked by `D16.insideL` on the box as it is (chart 0, `|x|, |y|, |z| ≤ r0`), as in `D16.Core.wstep`.
The `L` boxes are left to the local certificate (`D16.localOk`), see `RD2.CaSandwichL`.
Segments `crunL` / `csegL` / `cfinL` as `RD2.CaSeg`.
-/

namespace PackLean.RD2
open PackLean.D28 (RBox rboxWf split3)
open PackLean.D16

inductive CTokL where
  | split
  | D (m : Nat)
  | A (mu : List Int) (ts : List CTerm)
  | L

structure CStateL where
  stack : List RBox
  ok : Bool
  nA : Nat
  nD : Nat
  nL : Nat

def cleafOkL (P : Prob) (qa : Nat) (sb : Int × Nat) (b : RBox) : CTokL → Bool
  | .split => false
  | .D m => cleafOk P qa sb b (.D m)
  | .A mu ts => cleafOk P qa sb b (.A mu ts)
  | .L => insideL P b

def cstepL (P : Prob) (qa : Nat) (sb : Int × Nat) (s : CStateL) (t : CTokL) : CStateL :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    match t with
    | .split =>
      let (c1, c2) := split3 b
      { s with stack := c1 :: c2 :: rest,
               ok := s.ok && rboxWf b && decide (b.h0 - b.l0 > 2 ∨ b.h1 - b.l1 > 2 ∨ b.h2 - b.l2 > 2) }
    | .D _ => { s with stack := rest, ok := s.ok && rboxWf b && cleafOkL P qa sb b t, nD := s.nD + 1 }
    | .A .. => { s with stack := rest, ok := s.ok && rboxWf b && cleafOkL P qa sb b t, nA := s.nA + 1 }
    | .L => { s with stack := rest, ok := s.ok && rboxWf b && cleafOkL P qa sb b t, nL := s.nL + 1 }

/-- the whole far region: (every leaf passes and the 4 trees are used up, accepted, discarded, local) -/
def cfarRunL (P : Prob) (qa : Nat) (sb : Int × Nat) (toks : List CTokL) : Bool × Nat × Nat × Nat :=
  let s := toks.foldl (cstepL P qa sb) ⟨rRoots P.rden, true, 0, 0, 0⟩
  (s.ok && s.stack.isEmpty, s.nA, s.nD, s.nL)

/-! ## Segments (as `RD2.CaSeg`) -/

def cstEqL (a b : CStateL) : Bool :=
  a.ok == b.ok && a.nA == b.nA && a.nD == b.nD && a.nL == b.nL &&
  a.stack.length == b.stack.length && (a.stack.zip b.stack).all (fun p => KSeg.boxEq p.1 p.2)

theorem cstEqL_eq {a b : CStateL} (h : cstEqL a b = true) : a = b := by
  cases a; cases b
  simp only [cstEqL, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h6⟩, h4⟩, h5⟩ := h
  rw [KSeg.listEq h4 h5]; subst h1 h2 h3 h6; rfl

/-- from the state s, the steps i to j − 1 of toks -/
def crunL (P : Prob) (qa : Nat) (sb : Int × Nat) (toks : List CTokL) (s : CStateL) (i j : Nat) : CStateL :=
  ((toks.drop i).take (j - i)).foldl (cstepL P qa sb) s

theorem csegL {P : Prob} {qa : Nat} {sb : Int × Nat} {toks : List CTokL} {s t : CStateL} {i j : Nat}
    (hij : i ≤ j) (h : cstEqL (crunL P qa sb toks s i j) t = true) :
    (toks.drop i).foldl (cstepL P qa sb) s = (toks.drop j).foldl (cstepL P qa sb) t := by
  rw [← cstEqL_eq h, crunL, ← List.foldl_append]
  have e : toks.drop j = (toks.drop i).drop (j - i) := by
    rw [List.drop_drop]; congr 1; omega
  rw [e, List.take_append_drop]

theorem cfinL {P : Prob} {qa : Nat} {sb : Int × Nat} {toks : List CTokL} {s : CStateL} {j : Nat}
    (h : toks.length ≤ j) : (toks.drop j).foldl (cstepL P qa sb) s = s := by
  rw [List.drop_eq_nil_of_le h]; rfl

end PackLean.RD2
