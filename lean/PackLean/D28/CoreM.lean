import PackLean.D28.CoreS
import PackLean.D28.MixCore

/-! The R tree with mixed leaves M (rule Ca), RD2c stage 4, 2026-12-02. No Mathlib.

The tokens `TokM` are those of `Tok` plus the leaf `.M sl` (integer coefficients of four slots, in the order of
SLOTS in `d28_tetmix.py`: n, faces 0, 1, 3). An M leaf is checked by `MixCore.mixOk mixB P nb rb mixQA sl` (a copy of `Pack2.mixOk`, B = 256, QA = 2^40);
a D leaf is looked up in the table `DTab` as in RD2s stage 3; the other leaves use `leafOk`. Soundness (the mixed
version of `TetCover.far_cert`) is in `Formal/TetFarKM.lean`. `Core`, `CoreS` and `FarSeg` are not changed. -/

namespace PackLean.D28

/-- The packing base of the mixed leaves (`B` of `Pack2`) and the denominator `QA` of the weights. -/
def mixB : Nat := 256
def mixQA : Nat := 1099511627776

/-- The tokens of an R tree in preorder (`Tok` plus the mixed leaf `M`). -/
inductive TokM where
  | split
  | L
  | D (m : Nat)
  | A (v0 f0 f1 f2 f3 : Nat)
  | M (sl : List (List (Nat × List Int)))

/-- The leaf test: M by `MixCore.mixOk`, D by the table, L and A by `leafOk`. -/
def leafOkM (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) (rb : RBox) : TokM → Bool
  | .split => false
  | .L => leafOk P nb inL rb .L
  | .D m => dTabHas tab rb m
  | .A v0 f0 f1 f2 f3 => leafOk P nb inL rb (.A v0 f0 f1 f2 f3)
  | .M sl => MixCore.mixOk mixB P nb rb mixQA sl

/-- Same form as `wstep` (an M leaf counts as accepted). -/
def wstepM (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) (s : WState) (t : TokM) : WState :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    match t with
    | .split =>
      let (c1, c2) := split3 b
      { s with stack := c1 :: c2 :: rest, ok := s.ok && rboxWf b && decide (b.h0 - b.l0 > 2 ∨ b.h1 - b.l1 > 2 ∨ b.h2 - b.l2 > 2) }
    | .L => { s with stack := rest, ok := s.ok && rboxWf b && leafOkM P tab nb inL b t, nL := s.nL + 1 }
    | .D _ => { s with stack := rest, ok := s.ok && rboxWf b && leafOkM P tab nb inL b t, nD := s.nD + 1 }
    | .A .. => { s with stack := rest, ok := s.ok && rboxWf b && leafOkM P tab nb inL b t, nA := s.nA + 1 }
    | .M _ => { s with stack := rest, ok := s.ok && rboxWf b && leafOkM P tab nb inL b t, nA := s.nA + 1 }

/-- The segment check (`wsegOk` with M leaves). -/
def wsegOkM (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) (k0 : List RBox) (toks : List TokM)
    (k1 : List RBox) : Bool :=
  (toks.foldl (wstepM P tab nb inL) (wInit k0)).ok &&
    decide ((toks.foldl (wstepM P tab nb inL) (wInit k0)).stack = k1)

/-- The R tree of one n box. -/
def rtreeRunM (P : Prob) (tab : DTab) (nb : NBox) (toks : List TokM) : WState :=
  let inL := nInsideL P nb
  let s := toks.foldl (wstepM P tab nb inL) ⟨rRoots P.rden, nboxWf nb, 0, 0, 0⟩
  { s with ok := s.ok && s.stack.isEmpty }

/-- The pair (N, σN) (`Pair` with M leaves). -/
structure PairM where
  nb : NBox
  kmNum : Int
  kmDen : Nat
  toksN : List TokM
  toksM : List TokM

def pairOkM (P : Prob) (tab : DTab) (p : PairM) : Bool :=
  decide (0 < p.kmDen) && decide (p.nb.knum * p.kmDen + p.kmNum * p.nb.kden = 0) &&
    (rtreeRunM P tab p.nb p.toksN).ok && (rtreeRunM P tab (mirror p.nb p.kmNum p.kmDen) p.toksM).ok

end PackLean.D28
