import PackLean.NS5L.IvArith

/-!
# NS5L 段 4：pr3（三角柱 辺 1・長さ 1）の R* の近傍の管の型の検査（整数だけ、Mathlib なし、2026-12-06）

設計 `plan/NS5L_design.md` 25 節。座標は Lean の `prism 3 1`（頂点の角 `(2j+1)π/3`、面 0 の法線 `e₀`、高さ `√3/6`）。
`R* = Rz(−45°)`、正規化しない四元数 `q* = (1, 0, 0, Zc)`（`Zc = 1 − √2 = −tan 22.5°`）。

**管の座標**：`q = q* ⊗ (1, 0, 0, z) ⊗ (1, u₁, u₂, 0) = (A, A u₁ − B u₂, A u₂ + B u₁, B)`、
`A = 1 − Zc z`・`B = Zc + z`。多項式の変数は `(z, u₁, u₂)`（`IvArith.IP` の 3 変数）。

**面 0 の式**（`6` 倍、`N² ` の尺度）：`P = Σᵢ Aᵢ (3 σᵢ S N + (M V_{vᵢ})ᵢ) − R N²`。
`Aᵢ = M_{i0}`（面 0 の法線の像）、`V_j = 6·(頂点 j)`：`j = 2k + t`（`k` は角 `(2k+1)π/3`、`t = 0` は上 `+3`・
`t = 1` は下 `−3`）で `V = (√3, 3, ±3)`・`(−2√3, 0, ±3)`・`(√3, −3, ±3)`。`σᵢ = ±1` は `σᵢ Aᵢ ≥ 0` の向き。
`S`・`R` は `s* = √6/2`・`√3` の区間（分母 `C`）。

**葉**：`u = ρθ`（`θ` の 1 成分が ±1 の領域）。`P` の `u` を含まない部分 `P₀(z)` は `z² Q₀(z)`（`z⁰`・`z¹` の係数が
ちょうど 0 なのは実数の側で示す）。`H = (P − P₀)/ρ`。箱 `(z, ρ, θ₁, θ₂)`（分母 `D`）の上で
`A₀ > 0`・`A₁ < 0`（R* での向き）と、`σ₂ = ±1` の枝ごとに「`Q₀` の上限 ≤ 0 かつ `H` の上限 < 0」。
すると `P = z² Q₀ + ρ H ≤ 0`。意味づけ（実数の側）は次の手番（`Pr3l1Near.lean`、25 節）。
-/

namespace PackLean.NS5L.Core

/-- 根の定数の区間（分母 `C`）：`Zc = 1 − √2`、`S = √6/2`、`R = √3`。 -/
structure TB where
  C : Int
  Zc : Iv
  S : Iv
  R : Iv

namespace TB

def one (b : TB) : Iv := ⟨b.C, b.C⟩
def zero : Iv := ⟨0, 0⟩

/-- `A = 1 − Zc z`、`B = Zc + z`、`u₁`、`u₂`（変数 `(z, u₁, u₂)`）。 -/
def pA (b : TB) : IP := pLin b.one (ivNeg b.Zc) zero zero
def pB (b : TB) : IP := pLin b.Zc b.one zero zero
def pU1 (b : TB) : IP := pLin zero zero b.one zero
def pU2 (b : TB) : IP := pLin zero zero zero b.one

def qW (b : TB) : IP := b.pA
def qX (b : TB) : IP := pSub (pMul b.C b.pA b.pU1) (pMul b.C b.pB b.pU2)
def qY (b : TB) : IP := pAdd (pMul b.C b.pA b.pU2) (pMul b.C b.pB b.pU1)
def qZ (b : TB) : IP := b.pB

def ww (b : TB) : IP := pMul b.C b.qW b.qW
def xx (b : TB) : IP := pMul b.C b.qX b.qX
def yy (b : TB) : IP := pMul b.C b.qY b.qY
def zz (b : TB) : IP := pMul b.C b.qZ b.qZ
def xy (b : TB) : IP := pMul b.C b.qX b.qY
def wz (b : TB) : IP := pMul b.C b.qW b.qZ
def xz (b : TB) : IP := pMul b.C b.qX b.qZ
def wy (b : TB) : IP := pMul b.C b.qW b.qY
def yz (b : TB) : IP := pMul b.C b.qY b.qZ
def wx (b : TB) : IP := pMul b.C b.qW b.qX

def m00 (b : TB) : IP := pSub (pSub (pAdd b.ww b.xx) b.yy) b.zz
def m01 (b : TB) : IP := pScale 2 (pSub b.xy b.wz)
def m02 (b : TB) : IP := pScale 2 (pAdd b.xz b.wy)
def m10 (b : TB) : IP := pScale 2 (pAdd b.xy b.wz)
def m11 (b : TB) : IP := pSub (pSub (pAdd b.ww b.yy) b.xx) b.zz
def m12 (b : TB) : IP := pScale 2 (pSub b.yz b.wx)
def m20 (b : TB) : IP := pScale 2 (pSub b.xz b.wy)
def m21 (b : TB) : IP := pScale 2 (pAdd b.yz b.wx)
def m22 (b : TB) : IP := pSub (pSub (pAdd b.ww b.zz) b.xx) b.yy
def nn (b : TB) : IP := pAdd (pAdd (pAdd b.ww b.xx) b.yy) b.zz

/-- 行 `i` の `(M_{i0}, M_{i1}, M_{i2})`。 -/
def row (b : TB) : Nat → IP × IP × IP
  | 0 => (b.m00, b.m01, b.m02)
  | 1 => (b.m10, b.m11, b.m12)
  | _ => (b.m20, b.m21, b.m22)

/-- `(M V_j)ᵢ`、`V_j = 6·(頂点 j)`。 -/
def mv (b : TB) (i j : Nat) : IP :=
  let r := b.row i
  let c0 : IP := if j / 2 = 1 then pScale (-2) (pCmul b.C b.R r.1) else pCmul b.C b.R r.1
  let c1 : IP := if j / 2 = 0 then pScale 3 r.2.1 else if j / 2 = 1 then [] else pScale (-3) r.2.1
  let c2 : IP := if j % 2 = 0 then pScale 3 r.2.2 else pScale (-3) r.2.2
  pAdd (pAdd c0 c1) c2

/-- 面 0 の法線の像 `Aᵢ = M_{i0}`。 -/
def fA (b : TB) (i : Nat) : IP := (b.row i).1

/-- `3 σ S N`。 -/
def sn3 (b : TB) (σ : Int) : IP := pScale (3 * σ) (pCmul b.C b.S b.nn)

/-- 面 0 の式 `P = Σᵢ Aᵢ (3 σᵢ S N + (M V_{vᵢ})ᵢ) − R N²`（`σ = (σ₀, σ₁, σ₂)`、`v = (v₀, v₁, v₂)`）。 -/
def fP (b : TB) (σ0 σ1 σ2 : Int) (v0 v1 v2 : Nat) : IP :=
  pSub (pAdd (pAdd (pMul b.C (b.fA 0) (pAdd (b.sn3 σ0) (b.mv 0 v0)))
      (pMul b.C (b.fA 1) (pAdd (b.sn3 σ1) (b.mv 1 v1))))
      (pMul b.C (b.fA 2) (pAdd (b.sn3 σ2) (b.mv 2 v2))))
    (pCmul b.C b.R (pMul b.C b.nn b.nn))

end TB

/-! ## 葉の形（変数 `(z, ρ, θ₁, θ₂)`） -/

/-- `u` を含まない項（`z` だけ）を `z²` で割った `Q₀`（`z⁰`・`z¹` の項は捨てる：実数の側で 0）。 -/
def pQ0 (p : IP) : List (List Nat × Iv) :=
  (p.filter fun t => t.1.2.1 == 0 && t.1.2.2 == 0 && decide (2 ≤ t.1.1)).map
    fun t => ([t.1.1 - 2, 0, 0, 0], t.2)

/-- `u` を含む項を `ρ` で割った `H`：`z^{e₀} ρ^{e₁+e₂−1} θ₁^{e₁} θ₂^{e₂}`。 -/
def pH (p : IP) : List (List Nat × Iv) :=
  (p.filter fun t => !(t.1.2.1 == 0 && t.1.2.2 == 0)).map
    fun t => ([t.1.1, t.1.2.1 + t.1.2.2 - 1, t.1.2.1, t.1.2.2], t.2)

/-- `u` で割らない形：`z^{e₀} ρ^{e₁+e₂} θ₁^{e₁} θ₂^{e₂}`。 -/
def pFull (p : IP) : List (List Nat × Iv) :=
  p.map fun t => ([t.1.1, t.1.2.1 + t.1.2.2, t.1.2.1, t.1.2.2], t.2)

/-- 次数の最大（箱の長さ 4 で数える）。 -/
def dmax (B : List Iv) (ts : List (List Nat × Iv)) : Nat := ts.foldr (fun t m => max (tdegB B t.1) m) 0

/-- 区間の上限（`C D^dm` 倍）。 -/
def ivHi (B : List Iv) (D : Int) (ts : List (List Nat × Iv)) : Int := (polyIv B D (dmax B ts) ts).hi
def ivLo (B : List Iv) (D : Int) (ts : List (List Nat × Iv)) : Int := (polyIv B D (dmax B ts) ts).lo

/-- 枝 1 つの選び方：`(v₀, v₁, v₂)`。 -/
structure TChoice where
  v0 : Nat
  v1 : Nat
  v2 : Nat

/-- 管の木の領域 1 つ：箱の端（分母 `D`、変数 `(z, ρ, θ₁, θ₂)`）と、枝 `σ₂ = +1`・`−1` の選び方。 -/
structure TRegion where
  lo : List Int
  hi : List Int
  cp : TChoice
  cm : TChoice

/-- 選び方 1 つの検査：`Q₀ ≤ 0`（上限）かつ `H < 0`（上限）。 -/
def choiceOk (b : TB) (B : List Iv) (D : Int) (σ2 : Int) (c : TChoice) : Bool :=
  let P := b.fP 1 (-1) σ2 c.v0 c.v1 c.v2
  decide (ivHi B D (pQ0 P) ≤ 0) && decide (ivHi B D (pH P) < 0)

/-- 領域 1 つの検査：`A₀ > 0`、`A₁ < 0`、両方の枝。 -/
def regionOk (b : TB) (D : Int) (r : TRegion) : Bool :=
  let B := List.zipWith Iv.mk r.lo r.hi
  decide (0 < ivLo B D (pFull (b.fA 0))) && decide (ivHi B D (pFull (b.fA 1)) < 0) &&
    choiceOk b B D 1 r.cp && choiceOk b B D (-1) r.cm

end PackLean.NS5L.Core
