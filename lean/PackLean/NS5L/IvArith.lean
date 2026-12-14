import PackLean.NS5L.IvPoly

/-!
# NS5L 段 5：区間の係数の 3 変数の多項式と区間の四元数（整数だけ、Mathlib なし、2026-12-05）

設計 `plan/NS5L_design.md` 22 節。pr3l3 の近傍の式（`u` の多項式、係数は根 `(x*, y*, z*, s*, √3)` の式）を、
係数を **区間のまま** 持つ多項式の演算で Lean の中で作る（sympy の多項式を書き出して恒等式で結ぶ代わり）。
数はみな共通の分母 `C > 0` の分子の整数。積は分母 `C` に戻して外向きに丸める（`ivMulC`）。
意味づけは `NS5L/IvArithSound.lean`。

* `IP`：項 `(指数 (e₀, e₁, e₂), 係数の区間)` の並び。`pIns`（同じ指数があれば足す）・`pAdd`・`pSub`・
  `pScale`（整数倍）・`pCmul`（区間の定数倍）・`pMul`。
* `pRest`（定数項を除く）・`pLeaf`（近傍の木 `LocCore` の葉の項の形 `[ρ の指数, e₀, e₁, e₂]` へ）・
  `subOk`（計算した区間が書き出した区間に入る）。
* `IQ`：区間の四元数。`iqMul`・`iqConj`・`iqInt`（整数の四元数）・`rowDot`（整数の行との内積）。
-/

namespace PackLean.NS5L.Core

/-- 分母 `C` の区間どうしの積を分母 `C` に戻す（外向きに丸める。`C > 0` で `/` は切り下げ）。 -/
def ivMulC (C : Int) (I J : Iv) : Iv := ⟨mulLo I J / C, -((-(mulHi I J)) / C)⟩

/-- 区間の符号を変える。 -/
def ivNeg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩

/-- 3 変数の指数。 -/
abbrev Ex : Type := Nat × Nat × Nat

/-- 区間の係数の 3 変数の多項式。 -/
abbrev IP : Type := List (Ex × Iv)

/-- 指数が同じ。 -/
def exEq (a b : Ex) : Bool := a.1 == b.1 && a.2.1 == b.2.1 && a.2.2 == b.2.2

/-- 指数の和。 -/
def exAdd (a b : Ex) : Ex := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- 項を足す（同じ指数があれば係数を足し、なければ末尾に置く）。 -/
def pIns (e : Ex) (c : Iv) : IP → IP
  | [] => [(e, c)]
  | t :: ts => if exEq t.1 e then (t.1, t.2.add c) :: ts else t :: pIns e c ts

/-- 和。 -/
def pAdd (p q : IP) : IP := q.foldl (fun acc t => pIns t.1 t.2 acc) p

/-- 整数倍。 -/
def pScale (k : Int) (p : IP) : IP := p.map fun t => (t.1, t.2.scale k)

/-- 差。 -/
def pSub (p q : IP) : IP := pAdd p (pScale (-1) q)

/-- 区間の定数倍。 -/
def pCmul (C : Int) (c : Iv) (p : IP) : IP := p.map fun t => (t.1, ivMulC C c t.2)

/-- 1 項との積。 -/
def pMulT (C : Int) (e : Ex) (c : Iv) (q : IP) : IP := q.map fun t => (exAdd e t.1, ivMulC C c t.2)

/-- 積。 -/
def pMul (C : Int) (p q : IP) : IP := p.foldl (fun acc t => pAdd acc (pMulT C t.1 t.2 q)) []

/-- 1 次式 `c₀ + c₁ a + c₂ b + c₃ c`。 -/
def pLin (c0 c1 c2 c3 : Iv) : IP := [((0, 0, 0), c0), ((1, 0, 0), c1), ((0, 1, 0), c2), ((0, 0, 1), c3)]

/-- 定数項を除く。 -/
def pRest (p : IP) : IP := p.filter fun t => !(exEq t.1 (0, 0, 0))

/-- 近傍の木の葉の項の形へ：`u = ρθ` で `ρ` の指数は次数（`dv` なら 1 引く）。 -/
def pLeaf (dv : Bool) (p : IP) : List (List Nat × Iv) :=
  p.map fun t =>
    ([(if dv then t.1.1 + t.1.2.1 + t.1.2.2 - 1 else t.1.1 + t.1.2.1 + t.1.2.2), t.1.1, t.1.2.1, t.1.2.2],
      t.2)

/-- 項ごとに、指数が同じで、区間 `a` が区間 `b` に入る。 -/
def subOk : List (List Nat × Iv) → List (List Nat × Iv) → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    (a.1 == b.1) && decide (b.2.lo ≤ a.2.lo) && decide (a.2.hi ≤ b.2.hi) && subOk as bs
  | _, _ => false

/-! ## 区間の四元数 -/

/-- 区間の四元数 `(w, x, y, z)`。 -/
structure IQ where
  a : Iv
  b : Iv
  c : Iv
  d : Iv

/-- 整数の四元数（分母 `C`）。 -/
def iqInt (C : Int) (g0 g1 g2 g3 : Int) : IQ :=
  ⟨⟨C * g0, C * g0⟩, ⟨C * g1, C * g1⟩, ⟨C * g2, C * g2⟩, ⟨C * g3, C * g3⟩⟩

/-- 共役。 -/
def iqConj (p : IQ) : IQ := ⟨p.a, ivNeg p.b, ivNeg p.c, ivNeg p.d⟩

/-- 積（Hamilton の積、分母 `C` に戻す）。 -/
def iqMul (C : Int) (p q : IQ) : IQ :=
  ⟨(ivMulC C p.a q.a).add ((ivNeg (ivMulC C p.b q.b)).add ((ivNeg (ivMulC C p.c q.c)).add
      (ivNeg (ivMulC C p.d q.d)))),
   (ivMulC C p.a q.b).add ((ivMulC C p.b q.a).add ((ivMulC C p.c q.d).add (ivNeg (ivMulC C p.d q.c)))),
   (ivMulC C p.a q.c).add ((ivNeg (ivMulC C p.b q.d)).add ((ivMulC C p.c q.a).add (ivMulC C p.d q.b))),
   (ivMulC C p.a q.d).add ((ivMulC C p.b q.c).add ((ivNeg (ivMulC C p.c q.b)).add (ivMulC C p.d q.a)))⟩

/-- 整数の行 `(l₀, l₁, l₂, l₃)` との内積。 -/
def rowDot (l0 l1 l2 l3 : Int) (q : IQ) : Iv :=
  (q.a.scale l0).add ((q.b.scale l1).add ((q.c.scale l2).add (q.d.scale l3)))

/-- `n` より小さい全部の自然数で成り立つ。 -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

/-! ## 小さな試験 -/

-- (1 + a)(1 − a) = 1 − a²（分母 4）：定数 4、a の係数 0、a² の係数 −4。
example : (pMul 4 (pLin ⟨4, 4⟩ ⟨4, 4⟩ ⟨0, 0⟩ ⟨0, 0⟩) (pLin ⟨4, 4⟩ ⟨-4, -4⟩ ⟨0, 0⟩ ⟨0, 0⟩)).map
      (fun t => (t.1, t.2.lo, t.2.hi))
    = [((0, 0, 0), 4, 4), ((1, 0, 0), 0, 0), ((0, 1, 0), 0, 0), ((0, 0, 1), 0, 0), ((2, 0, 0), -4, -4),
       ((1, 1, 0), 0, 0), ((1, 0, 1), 0, 0), ((0, 2, 0), 0, 0), ((0, 1, 1), 0, 0), ((0, 0, 2), 0, 0)] := by
  decide +kernel

-- 丸め：[1/3, 1/3]·[1/3, 1/3]（分母 3 で 1·1 = 1、分母 3 に戻すと 1/3 → [0, 1]）。
example : (ivMulC 3 ⟨1, 1⟩ ⟨1, 1⟩).lo = 0 ∧ (ivMulC 3 ⟨1, 1⟩ ⟨1, 1⟩).hi = 1 := by decide +kernel

-- i·j = k。
example : (iqMul 1 (iqInt 1 0 1 0 0) (iqInt 1 0 0 1 0)).d.lo = 1 := by decide +kernel

end PackLean.NS5L.Core
