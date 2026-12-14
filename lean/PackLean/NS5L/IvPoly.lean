import PackLean.NS5L.Core

/-!
# NS5L 段 5：整数の区間の係数の多項式を、整数の箱の上で区間で評価する（Mathlib なし、2026-12-05）

設計 `plan/NS5L_design.md` 18.3 節の部品 1（`IvPoly`）。pr3l3 の近傍の木の葉の検査と、その係数の区間の検査の
両方に使う。数は整数だけ（ℚ はカーネルの `decide` で止まる、guidelines/12）。意味づけは `NS5L/IvPolySound.lean`。

* 箱 `B : List Iv`：変数 `xⱼ` について `D·xⱼ ∈ B[j]`（分母 `D` は共通）。
* 項 `(e, c)`：指数の並び `e`（変数の数と同じ長さ）と、係数 `cf` について `C·cf ∈ c` の区間。
* `polyIv B D dm ts`：`C·D^dm·Σ cf·x^e` の区間（`dm` はどの項の次数より大きいか等しい）。
  項ごとに `c × Π (B[j])^{e_j}`（積は 4 つの角の最小・最大、冪は積の繰り返し）を `D^(dm − 次数)` 倍して足す。
-/

namespace PackLean.NS5L.Core

/-- 区間の積（4 つの角の最小・最大）。 -/
def ivM (I J : Iv) : Iv := ⟨mulLo I J, mulHi I J⟩

/-- 区間の冪（積の繰り返し）。 -/
def ivPow (I : Iv) : Nat → Iv
  | 0 => ⟨1, 1⟩
  | n + 1 => ivM I (ivPow I n)

/-- 単項式の区間 `Π (B[j])^{e_j}`（短い方の長さまで）。 -/
def monoIv : List Iv → List Nat → Iv
  | I :: Is, e :: es => ivM (ivPow I e) (monoIv Is es)
  | _, _ => ⟨1, 1⟩

/-- 単項式の次数（箱の長さまで数える）。 -/
def tdegB : List Iv → List Nat → Nat
  | _ :: Is, e :: es => e + tdegB Is es
  | _, _ => 0

/-- 項 1 つの区間（`D^(dm − 次数)` 倍）。 -/
def termIv (B : List Iv) (D : Int) (dm : Nat) (e : List Nat) (c : Iv) : Iv :=
  (ivM c (monoIv B e)).scale (D ^ (dm - tdegB B e))

/-- 多項式の区間。 -/
def polyIv (B : List Iv) (D : Int) (dm : Nat) : List (List Nat × Iv) → Iv
  | [] => ⟨0, 0⟩
  | t :: ts => (termIv B D dm t.1 t.2).add (polyIv B D dm ts)

/-- どの項の次数も `dm` 以下。 -/
def degOk (B : List Iv) (dm : Nat) (ts : List (List Nat × Iv)) : Bool :=
  ts.all fun t => decide (tdegB B t.1 ≤ dm)

/-- 整数係数の多項式（係数の区間は 1 点）。 -/
def exactTerms (p : List (List Nat × Int)) : List (List Nat × Iv) :=
  p.map fun t => (t.1, ⟨t.2, t.2⟩)

/-- 次数の最大。 -/
def maxDeg (B : List Iv) (p : List (List Nat × Int)) : Nat :=
  p.foldr (fun t m => max (tdegB B t.1) m) 0

/-- **係数の区間の検査。** 整数係数の多項式 `p`（変数の箱 `B`、分母 `D`）の値 `cf` について
`C·cf ∈ I`：`polyIv` の区間 `[lo, hi]`（`D^dm·cf` の区間）から `I.lo·D^dm ≤ C·lo`・`C·hi ≤ I.hi·D^dm`。 -/
def coefOk (B : List Iv) (D C : Int) (p : List (List Nat × Int)) (I : Iv) : Bool :=
  let dm := maxDeg B p
  let J := polyIv B D dm (exactTerms p)
  decide (I.lo * D ^ dm ≤ C * J.lo) && decide (C * J.hi ≤ I.hi * D ^ dm)

/-- 係数の並び全部の検査（長さも同じ）。 -/
def coefsOk (B : List Iv) (D C : Int) : List (List (List Nat × Int)) → List Iv → Bool
  | [], [] => true
  | p :: ps, I :: Is => coefOk B D C p I && coefsOk B D C ps Is
  | _, _ => false

end PackLean.NS5L.Core
