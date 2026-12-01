/-!
# A9q stage 4: the integer tower `ℤ[φ][√c₁][√c₃]`, computation only (no Mathlib)

The data and the operations of `A9q.Tower` (split off on 2026-11-29 so that the Bool checks of `A9q.LocalXCore` do
not import Mathlib); the real embedding `toR` and the soundness of `sgn` stay in `A9q.Tower`.
-/

namespace PackLean.A9q.Tower

/-- the sign rule for `a + b√d` from the signs of `a`, `b` and `a² − b²d` -/
def comb (sa sb sD : Int) : Int :=
  if sb = 0 then sa else if sa = 0 then sb else if sa = sb then sa else sa * sD

structure Zp where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Zp
def add (x y : Zp) : Zp := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Zp) : Zp := ⟨-x.a, -x.b⟩
def sub (x y : Zp) : Zp := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Zp) : Zp := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def ofInt (n : Int) : Zp := ⟨n, 0⟩
/-- `a + bφ = ((2a + b) + b√5)/2` -/
def sgn (x : Zp) : Int :=
  comb (Int.sign (2 * x.a + x.b)) (Int.sign x.b) (Int.sign ((2 * x.a + x.b) ^ 2 - 5 * x.b ^ 2))
end Zp

/-- `c₁ = 3(13 + √5)/2 = 18 + 3φ`, `c₃ = (15 + 3√5)/2 = 6 + 3φ` -/
def C1 : Zp := ⟨18, 3⟩
def C3 : Zp := ⟨6, 3⟩

structure L1 where
  a : Zp
  b : Zp
deriving DecidableEq, Repr

namespace L1
def add (x y : L1) : L1 := ⟨x.a.add y.a, x.b.add y.b⟩
def neg (x : L1) : L1 := ⟨x.a.neg, x.b.neg⟩
def sub (x y : L1) : L1 := ⟨x.a.sub y.a, x.b.sub y.b⟩
def mul (x y : L1) : L1 := ⟨(x.a.mul y.a).add (C1.mul (x.b.mul y.b)), (x.a.mul y.b).add (x.b.mul y.a)⟩
def ofZp (x : Zp) : L1 := ⟨x, ⟨0, 0⟩⟩
def sgn (x : L1) : Int := comb x.a.sgn x.b.sgn ((x.a.mul x.a).sub (C1.mul (x.b.mul x.b))).sgn
end L1

structure T where
  a : L1
  b : L1
deriving DecidableEq, Repr

def C3L : L1 := L1.ofZp C3

namespace T
def add (x y : T) : T := ⟨x.a.add y.a, x.b.add y.b⟩
def neg (x : T) : T := ⟨x.a.neg, x.b.neg⟩
def sub (x y : T) : T := ⟨x.a.sub y.a, x.b.sub y.b⟩
def mul (x y : T) : T := ⟨(x.a.mul y.a).add (C3L.mul (x.b.mul y.b)), (x.a.mul y.b).add (x.b.mul y.a)⟩
def ofInt (n : Int) : T := ⟨L1.ofZp (Zp.ofInt n), L1.ofZp (Zp.ofInt 0)⟩
def sgn (x : T) : Int := comb x.a.sgn x.b.sgn ((x.a.mul x.a).sub (C3L.mul (x.b.mul x.b))).sgn
end T

end PackLean.A9q.Tower
