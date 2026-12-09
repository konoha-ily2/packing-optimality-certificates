/-!
# A12 F0: one-variable integer polynomials, computation only (no Mathlib)

Lists of integers, lowest degree first (`[a₀, a₁, …]` is `a₀ + a₁ t + …`). Everything here is plain `Int`
arithmetic meant for `decide +kernel`; the real meaning (`upEval`) and the soundness are in `A12.Poly1Sem`.

* `upAdd` pads with zeros (unlike `D28.fadd`, which truncates with `zipWith`).
* `upModMonic f a` subtracts multiples `c·xᵏ·f` of a **monic** `f` from the top of `a`; it never divides.
* `upHom c D a` is `D^(len a) · a((c + w)/D)` as a polynomial in `w` (integer Taylor shift).
* `upAbs a h` is `Σ |aₖ| hᵏ` (an upper bound for `|a(w)|` when `|w| ≤ h`).
* `posStep`/`posRun`: `a > 0` on `[c/D, (c + k h)/D]` cut into `k` steps of width `h/D`.
-/

namespace PackLean.A12

/-- A polynomial with integer coefficients, lowest degree first. -/
abbrev UP := List Int

/-- Sum, padding the shorter list with zeros. -/
def upAdd : UP → UP → UP
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: upAdd a b

def upSmul (c : Int) (a : UP) : UP := a.map (c * ·)

def upNeg (a : UP) : UP := upSmul (-1) a

/-- Product (convolution, by Horner in the first factor). -/
def upMul : UP → UP → UP
  | [], _ => []
  | x :: a, b => upAdd (upSmul x b) (0 :: upMul a b)

/-- Derivative: `(c + t·g)′ = g + t·g′`. -/
def upDeriv : UP → UP
  | [] => []
  | _ :: a => upAdd a (0 :: upDeriv a)

/-- `(c + w) · a(w)`. -/
def upMulLin (c : Int) (a : UP) : UP := upAdd (upSmul c a) (0 :: a)

/-- `upHom c D a (w) = D ^ a.length · a((c + w)/D)`. -/
def upHom (c D : Int) : UP → UP
  | [] => []
  | x :: a => upAdd [x * D ^ (a.length + 1)] (upMulLin c (upHom c D a))

/-- `Σ |aₖ| hᵏ` (Horner). -/
def upAbs (h : Int) : UP → Int
  | [] => 0
  | x :: a => x.natAbs + h * upAbs h a

/-- The value at `0` (the constant term). -/
def upHead : UP → Int
  | [] => 0
  | x :: _ => x

/-- Strictly positive on `|w| ≤ h`: `a₀ > h · Σ_{k≥1} |aₖ| h^(k-1)`. -/
def upPosNear (h : Int) : UP → Bool
  | [] => false
  | x :: a => decide (h * upAbs h a < x)

/-- `a > 0` on `[c/D, (c + h)/D]`. -/
def posStep (a : UP) (c h D : Int) : Bool := upPosNear h (upHom c D a)

/-- `a > 0` on `[c/D, (c + k·h)/D]`, in `k` steps of width `h/D`. -/
def posRun (a : UP) (c h D : Int) : Nat → Bool
  | 0 => posStep a c 0 D
  | k + 1 => posStep a c h D && posRun a (c + h) h D k

/-- The real roots of `f` in `[c/D, (c + k h)/D]` are at most one: `f′ > 0` or `f′ < 0` there. -/
def uniqOk (f : UP) (c h D : Int) (k : Nat) : Bool :=
  posRun (upDeriv f) c h D k || posRun (upNeg (upDeriv f)) c h D k

/-- Sign change of `f` between `lo/D` and `hi/D` (via the constant terms of `upHom`). -/
def rootOk (f : UP) (lo hi D : Int) : Bool :=
  decide (0 < D) && decide (lo ≤ hi) &&
  ((decide (upHead (upHom lo D f) ≤ 0) && decide (0 ≤ upHead (upHom hi D f))) ||
   (decide (0 ≤ upHead (upHom lo D f)) && decide (upHead (upHom hi D f) ≤ 0)))

/-! ## Reduction modulo a monic polynomial (the Bool side of F3) -/

/-- Drop trailing zeros. -/
def upTrim (a : UP) : UP := (a.reverse.dropWhile (· == 0)).reverse

/-- Pad with zeros to length `d` (never cuts). -/
def upPad (d : Nat) (a : UP) : UP := a ++ List.replicate (d - a.length) 0

/-- One step: if `a` has length `> d = deg f`, subtract `(top a) · x^(len a - 1 - d) · f` and drop the top,
which is `0` when `f` is monic. The drop is guarded by a test, so the value never depends on monicity. -/
def upSubTop (f : UP) (a : UP) : UP :=
  let d := f.length - 1
  if a.length ≤ d then a
  else
    let c := a.getLastD 0
    let k := a.length - 1 - d
    let s := upAdd a (List.replicate k 0 ++ upSmul (-c) f)
    if s.getLastD 0 == 0 then s.dropLast else s

/-- Reduce `a` modulo the monic `f`, with fuel `len a`. -/
def upModMonic (f : UP) (a : UP) : UP :=
  (List.range a.length).foldl (fun b _ => upSubTop f b) a

/-- `f` is monic of degree `≥ 1`. -/
def monicOk (f : UP) : Bool := decide (2 ≤ f.length) && f.getLastD 0 == 1

/-- The product in `ℤ[x]/(f)`, as a list of length `deg f`. -/
def kMul (f : UP) (a b : UP) : UP := upPad (f.length - 1) (upModMonic f (upMul a b))

/-- All coefficients are zero. -/
def upIsZero (a : UP) : Bool := a.all (· == 0)

end PackLean.A12
