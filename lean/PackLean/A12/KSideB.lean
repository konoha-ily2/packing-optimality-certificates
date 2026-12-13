import PackLean.A12.KTab
import PackLean.A12.LExt

/-!
# A14 stage 3: the Bool checks of the `K` side that do not depend on the pair

Written by hand (Claude, Opus 5.5); no third-party review.  Design: `plan/A12f_design.md` §23
(`plan/A14s2_review.md`, item 2 of "to fix").  Definitions only; their meaning is `A12/KSide.lean`.

`Test/DodDodK.lean` reads the sign checks of the weights of dodindod from nine named facts and cases on the
members of its one W group by hand.  Here the same checks are one Bool for any number of W groups:

* `lsgF`: the sign of an element `u ++ v` of `L = K[√D]` (the `lsg` of the data files).
* `wlenB`: the shapes of the weights (`om j k`, one list per W group) and of the scales `mL j`.
* `wsgB`: for every W group `j`: `mL j > 0`, and for every member `(k, c̄)`: `ω_{j,k} > 0`,
  `ω_{j,k} − (c̄ − η) mL_j > 0`, `(c̄ + η) mL_j − ω_{j,k} > 0`.  The scale `mL j` is an element of `L` (for
  dodindod it is the integer `Mw`, that is `Mw · 1`; for icoinico it is the common denominator `d_j` of the
  multipliers `n_{j,k} / d_j`, so that no inverse in `L` is needed).
-/

namespace PackLean.A12.KSideB

open PackLean.D28 (FE fadd fsmul nth)

/-- The sign of an element of `L` (`u ++ v`, value `u + √D v`). -/
def lsgF (Pf : UP) (sqb : List (Int × Int)) (Dp : List Int) (x : List Int) : Option Int :=
  qsgn (kMul Pf) (ksgn sqb) Dp (x.take (Pf.length - 1)) (x.drop (Pf.length - 1))

/-- Every list has length `n`. -/
def lensB (n : Nat) (xs : List (List Int)) : Bool := xs.all (fun g => decide (g.length = n))

/-- The shapes of the weights: the members of every W group are candidates (`< nc`), their weights and the
scale of the group have length `n`. -/
def wlenB (n nc : Nat) (Wl : List (List (Nat × Nat))) (om : List (List (List Int))) (mL : List (List Int)) :
    Bool :=
  (List.range Wl.length).all fun j =>
    decide ((nth mL j []).length = n) &&
    (nth Wl j []).all fun x => decide (x.1 < nc) && decide ((nth (nth om j []) x.1 []).length = n)

/-- The signs of the weights against the integers `c̄` of the W groups and the allowed error `eta`. -/
def wsgB (sg : List Int → Option Int) (Wl : List (List (Nat × Nat))) (eta : Int)
    (om : List (List (List Int))) (mL : List (List Int)) : Bool :=
  (List.range Wl.length).all fun j =>
    decide (sg (nth mL j []) = some 1) &&
    (nth Wl j []).all fun x =>
      decide (sg (nth (nth om j []) x.1 []) = some 1) &&
      decide (sg (fadd (nth (nth om j []) x.1 []) (fsmul (-((x.2 : Int) - eta)) (nth mL j []))) = some 1) &&
      decide (sg (fadd (fsmul ((x.2 : Int) + eta) (nth mL j [])) (fsmul (-1) (nth (nth om j []) x.1 []))) = some 1)

end PackLean.A12.KSideB
