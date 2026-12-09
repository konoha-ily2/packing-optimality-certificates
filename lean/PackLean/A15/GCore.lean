import PackLean.A12.Poly1
import PackLean.D40.Core

/-!
# A15 stage 1: Bool parts (no Mathlib) -- Q5, interval for g, cofactors, `upIv`, 6-variable constants and variables

Only the Bool definitions, moved from `GRoot` and `Poly6` (2026-12-06), so that the segment modules need not import Mathlib
(importing Mathlib adds 9 GB of memory peak and 27 s per job; figures from design notes §15). Meaning and soundness stay in `GRoot` and `Poly6`.
-/

namespace PackLean.A15

open PackLean.A12
open PackLean.D40 (Mono Poly incAt)

/-- Q5 (from low degree). The reverse of `Q5` [8, 81, 188, −156, −264, 171] in the JSON. -/
def Q5 : UP := [171, -264, -156, 188, 81, 8]

/-- Denominator 2²⁰⁰ of the interval for g. -/
def gD : Int := 2 ^ 200
/-- Numerator of the lower end of the interval for g (`gbracket(200)` of stage 0, integer bisection). -/
def gLo : Int := 1050740641187842866981270621339616256124930170590877988265182
/-- Numerator of the upper end of the interval for g (= gLo + 1). -/
def gHi : Int := 1050740641187842866981270621339616256124930170590877988265183


/-- `Q5 · w = a` (coefficientwise, trailing zeros ignored). -/
def cofOk (a w : UP) : Bool := upIsZero (upAdd (upMul Q5 w) (upNeg a))


/-- `D^(len a) · a(N/D)` in integers (Horner). -/
def upEvQ (N D : Int) : UP → Int
  | [] => 0
  | x :: a => x * D ^ (a.length + 1) + N * upEvQ N D a

/-- Positive and negative parts of the coefficients. -/
def upPosP (a : UP) : UP := a.map (fun x => max x 0)
def upNegP (a : UP) : UP := a.map (fun x => min x 0)

/-- Enclosure of a(t) (denominator D^(len a)): t ∈ [lo/D, hi/D], 0 ≤ lo. -/
def upIv (lo hi D : Int) (a : UP) : Int × Int :=
  (upEvQ lo D (upPosP a) + upEvQ hi D (upNegP a), upEvQ hi D (upPosP a) + upEvQ lo D (upNegP a))


def gIv (a : UP) : Int × Int := upIv gLo gHi gD a


/-- Zero exponent in 6 variables. -/
def zm6 : Mono := [0, 0, 0, 0, 0, 0]
/-- Constant in 6 variables. -/
def pconst6 (c : Int) : Poly := if c == 0 then [] else [(zm6, c)]
/-- The i-th of the 6 variables (i = 5 is g). -/
def pvar6 (i : Nat) : Poly := [(incAt zm6 i, 1)]


end PackLean.A15
