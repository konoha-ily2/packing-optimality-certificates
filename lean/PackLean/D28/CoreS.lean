import PackLean.D28.FarSeg

/-! Shared D leaves (RD2s stage 3, 2026-12-01). No Mathlib.

The D case of `TetCover.Good` (`discLb P b m > 0`) reads neither the n box nor `inL`. So the table `DTab`
of the distinct (R box, rotation index) is checked once (`dTabOk`), and the segment check `wsegOkS`
only looks a D leaf up in the table instead of computing `discLb`.
`wstepS` differs from `wstep` only at the D leaf. The bridge (`wsegOkS` → `WSeg`) is `Formal/TetFarKDS.lean`.
`D28/Core.lean` and `FarSeg.lean` are not changed. -/

namespace PackLean.D28

/-- The table of D boxes: (R box, rotation index m). -/
abbrev DTab := List (RBox × Nat)

/-- The check of the table: every row passes the same test as the D case of `leafOk`. -/
def dTabOk (P : Prob) (tab : DTab) : Bool :=
  tab.all (fun e => decide (e.2 < P.rots.length) && decide (discLb P e.1 e.2 > 0))

/-- Lookup: whether (rb, m) is in the table (m is compared first). -/
def dTabHas (tab : DTab) (rb : RBox) (m : Nat) : Bool :=
  tab.any (fun e => e.2 == m && decide (e.1 = rb))

/-- The leaf test (D looks the table up, the others are `leafOk`). -/
def leafOkS (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) (rb : RBox) (t : Tok) : Bool :=
  match t with
  | .D m => dTabHas tab rb m
  | _ => leafOk P nb inL rb t

/-- Same as `wstep`, with the leaf test `leafOkS`. -/
def wstepS (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) (s : WState) (t : Tok) : WState :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    match t with
    | .split =>
      let (c1, c2) := split3 b
      { s with stack := c1 :: c2 :: rest, ok := s.ok && rboxWf b && decide (b.h0 - b.l0 > 2 ∨ b.h1 - b.l1 > 2 ∨ b.h2 - b.l2 > 2) }
    | .L => { s with stack := rest, ok := s.ok && rboxWf b && leafOkS P tab nb inL b t, nL := s.nL + 1 }
    | .D _ => { s with stack := rest, ok := s.ok && rboxWf b && leafOkS P tab nb inL b t, nD := s.nD + 1 }
    | .A .. => { s with stack := rest, ok := s.ok && rboxWf b && leafOkS P tab nb inL b t, nA := s.nA + 1 }

/-- The segment check (`wsegOk` with the table). -/
def wsegOkS (P : Prob) (tab : DTab) (nb : NBox) (inL : Bool) (k0 : List RBox) (toks : List Tok)
    (k1 : List RBox) : Bool :=
  (toks.foldl (wstepS P tab nb inL) (wInit k0)).ok &&
    decide ((toks.foldl (wstepS P tab nb inL) (wInit k0)).stack = k1)

end PackLean.D28
