import PackLean.NS5L.IvArith

/-!
# NS5L 段 5：pr3l3 の近傍の式を区間の係数の多項式で組み立てる（整数だけ、Mathlib なし、2026-12-05）

設計 `plan/NS5L_design.md` 22 節。`q = q*⊗(1, u)`（`q* = (1, x, y, z)`、`u = (a, b, c)`）の成分は `u` の 1 次式で
係数は `±1, ±x, ±y, ±z`。根の箱 `(X, Y, Z, S, R)`（分母 `C`）から、回転の行列 `M(q)`・`N = |q|²` と

* 幅の式 `fW0`・`fW1`・`fW2`（`2r` 倍）：`(M(V₄ − V₁))₀ − 2 r s N`、`(M(V₀ − V₃))₂ − 2 r s N`、`(M(V₀ − V₅))₂ − 2 r s N`
* 面 4 の法線 `fA i = (M A)ᵢ`（`A = 2 a₄ = (1, −r, 0)`）
* 面 4 の値 `fG0`・`fG1`（`4r` 倍）：`Σᵢ (M A)ᵢ (r s N + (M V_{vᵢ})ᵢ) − 2 N²`、`v = (1, 2, 3)` と `(1, 2, 5)`

を作る。`Vₐ = 2r·vₐ` は NS5 の頂点（`pr3l3_cert_ns5g.VS`）の `2r` 倍：`(2, 0, ±3r)`・`(−1, r, ±3r)`・`(−1, −r, ±3r)`。
実数の側の同じ形の式と意味づけは `NS5L/Pr3Near.lean`。
-/

namespace PackLean.NS5L.Core

/-- 根の箱（分母 `C`）。 -/
structure NB where
  C : Int
  X : Iv
  Y : Iv
  Z : Iv
  S : Iv
  R : Iv

namespace NB

def one (b : NB) : Iv := ⟨b.C, b.C⟩

def qW (b : NB) : IP := pLin b.one (ivNeg b.X) (ivNeg b.Y) (ivNeg b.Z)
def qX (b : NB) : IP := pLin b.X b.one (ivNeg b.Z) b.Y
def qY (b : NB) : IP := pLin b.Y b.Z b.one (ivNeg b.X)
def qZ (b : NB) : IP := pLin b.Z (ivNeg b.Y) b.X b.one

def ww (b : NB) : IP := pMul b.C b.qW b.qW
def xx (b : NB) : IP := pMul b.C b.qX b.qX
def yy (b : NB) : IP := pMul b.C b.qY b.qY
def zz (b : NB) : IP := pMul b.C b.qZ b.qZ
def xy (b : NB) : IP := pMul b.C b.qX b.qY
def wz (b : NB) : IP := pMul b.C b.qW b.qZ
def xz (b : NB) : IP := pMul b.C b.qX b.qZ
def wy (b : NB) : IP := pMul b.C b.qW b.qY
def yz (b : NB) : IP := pMul b.C b.qY b.qZ
def wx (b : NB) : IP := pMul b.C b.qW b.qX

def m00 (b : NB) : IP := pSub (pSub (pAdd b.ww b.xx) b.yy) b.zz
def m01 (b : NB) : IP := pScale 2 (pSub b.xy b.wz)
def m02 (b : NB) : IP := pScale 2 (pAdd b.xz b.wy)
def m10 (b : NB) : IP := pScale 2 (pAdd b.xy b.wz)
def m11 (b : NB) : IP := pSub (pSub (pAdd b.ww b.yy) b.xx) b.zz
def m12 (b : NB) : IP := pScale 2 (pSub b.yz b.wx)
def m20 (b : NB) : IP := pScale 2 (pSub b.xz b.wy)
def m21 (b : NB) : IP := pScale 2 (pAdd b.yz b.wx)
def m22 (b : NB) : IP := pSub (pSub (pAdd b.ww b.zz) b.xx) b.yy
def nn (b : NB) : IP := pAdd (pAdd (pAdd b.ww b.xx) b.yy) b.zz

/-- `r s N`。 -/
def rsn (b : NB) : IP := pCmul b.C (ivMulC b.C b.R b.S) b.nn

/-- `r·p`。 -/
def rm (b : NB) (p : IP) : IP := pCmul b.C b.R p

def fW0 (b : NB) : IP :=
  pSub (pAdd (pAdd (pScale (-3) b.m00) (pScale (-1) (b.rm b.m01))) (pScale 6 (b.rm b.m02))) (pScale 2 b.rsn)
def fW1 (b : NB) : IP :=
  pSub (pAdd (pAdd (pScale 3 b.m20) (pScale (-1) (b.rm b.m21))) (pScale 6 (b.rm b.m22))) (pScale 2 b.rsn)
def fW2 (b : NB) : IP :=
  pSub (pAdd (pAdd (pScale 3 b.m20) (b.rm b.m21)) (pScale 6 (b.rm b.m22))) (pScale 2 b.rsn)

def fA0 (b : NB) : IP := pSub b.m00 (b.rm b.m01)
def fA1 (b : NB) : IP := pSub b.m10 (b.rm b.m11)
def fA2 (b : NB) : IP := pSub b.m20 (b.rm b.m21)

/-- `r s N + (M V₁)₀`。 -/
def t0 (b : NB) : IP := pAdd b.rsn (pSub (pScale 2 b.m00) (pScale 3 (b.rm b.m02)))
/-- `r s N + (M V₂)₁`。 -/
def t1 (b : NB) : IP := pAdd b.rsn (pAdd (pSub (b.rm b.m11) b.m10) (pScale 3 (b.rm b.m12)))
/-- `r s N + (M V₃)₂`。 -/
def t2a (b : NB) : IP := pAdd b.rsn (pSub (pSub (b.rm b.m21) b.m20) (pScale 3 (b.rm b.m22)))
/-- `r s N + (M V₅)₂`。 -/
def t2b (b : NB) : IP := pAdd b.rsn (pSub (pScale (-1) (pAdd (b.rm b.m21) b.m20)) (pScale 3 (b.rm b.m22)))

def fG (b : NB) (t2 : IP) : IP :=
  pSub (pAdd (pAdd (pMul b.C b.fA0 b.t0) (pMul b.C b.fA1 b.t1)) (pMul b.C b.fA2 t2))
    (pScale 2 (pMul b.C b.nn b.nn))
def fG0 (b : NB) : IP := b.fG b.t2a
def fG1 (b : NB) : IP := b.fG b.t2b

end NB

end PackLean.NS5L.Core
