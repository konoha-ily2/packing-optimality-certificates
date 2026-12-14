import PackLean.NS5L.Pr3l1NearCore

/-!
# NS5L 段 5：pr5l15（五角柱 辺 1・長さ 3/2）の R* の近傍の管の型の検査（整数だけ、Mathlib なし、2026-12-07 夜、pr5l2 からの写し）

設計 `plan/NS5L_design.md` 38 節（37 節の pr5l2 の写し）。`Pr6l3NearCore`（`Core6`）の一般化で、四元数の部分（`Core.TB`）はそのまま使い、
`q* = (1, 0, 0, Zc)` の `Zc` だけ件の表で替える（pr5l15 は `R* = Rz(−36°)`、`Zc = −tan 18°`）。

**面 0 の式**（`N²` の尺度）：`P = Σᵢ Aᵢ (σᵢ S N + (M V_{vᵢ})ᵢ) − K N²`。
`V_j = 2·(頂点 j)`、`j = 2k + t`（`k` は角 `(2k+1)π/5`、`t = 0` は上 `+L`・`t = 1` は下 `−L`）。
五角形の頂点の座標は 1 つの定数の整数倍で書けないので、`x`・`y` を区間の表 `X k`・`Y k`（分母 `C`）で持つ。
`K = 2·inr 5`、`S = s*`。

`Pr5l2NearCore`（`Core5`）との違いは 1 つ：長さ `L = 3/2` が整数でないので、頂点の `z`（`±L`）を整数 `L` でなく
区間 `Lz`（分母 `C`、1 点）で持ち、`pScale` を `pCmul` に替えた。
-/

namespace PackLean.NS5L.Core5h

open PackLean.NS5L.Core

/-- 駒の定数の表（分母は `TB.C`）：`S = s*`、`K = 2·inr`、頂点 `2·(x, y) = (X k, Y k)`、長さ `Lz`（区間）。 -/
structure VB where
  S : Iv
  K : Iv
  X : Nat → Iv
  Y : Nat → Iv
  Lz : Iv

/-- `2·(頂点 j の z) = ±L`（区間）。 -/
def zc (v : VB) (j : Nat) : Iv := if j % 2 = 0 then v.Lz else ivNeg v.Lz

/-- `(M V_j)ᵢ`。 -/
def mv (b : TB) (v : VB) (i j : Nat) : IP :=
  let r := b.row i
  pAdd (pAdd (pCmul b.C (v.X (j / 2)) r.1) (pCmul b.C (v.Y (j / 2)) r.2.1)) (pCmul b.C (zc v j) r.2.2)

/-- `σ S N`。 -/
def sn (b : TB) (v : VB) (σ : Int) : IP := pScale σ (pCmul b.C v.S b.nn)

/-- 面 0 の式 `P = Σᵢ Aᵢ (σᵢ S N + (M V_{vᵢ})ᵢ) − K N²`。 -/
def fP (b : TB) (v : VB) (σ0 σ1 σ2 : Int) (v0 v1 v2 : Nat) : IP :=
  pSub (pAdd (pAdd (pMul b.C (b.fA 0) (pAdd (sn b v σ0) (mv b v 0 v0)))
      (pMul b.C (b.fA 1) (pAdd (sn b v σ1) (mv b v 1 v1))))
      (pMul b.C (b.fA 2) (pAdd (sn b v σ2) (mv b v 2 v2))))
    (pCmul b.C v.K (pMul b.C b.nn b.nn))

/-- 選び方 1 つの検査：`H < 0`（上限）。`u = 0` の部分は実数の側の閉じた式で 0 以下。 -/
def choiceOk (b : TB) (v : VB) (B : List Iv) (D : Int) (σ2 : Int) (c : TChoice) : Bool :=
  decide (ivHi B D (pH (fP b v 1 (-1) σ2 c.v0 c.v1 c.v2)) < 0)

/-- 法線の符号の検査：`A₀ > 0`、`A₁ < 0`。 -/
def signOk (b : TB) (B : List Iv) (D : Int) : Bool :=
  decide (0 < ivLo B D (pFull (b.fA 0))) && decide (ivHi B D (pFull (b.fA 1)) < 0)

/-- 領域 1 つの検査：`A₀ > 0`、`A₁ < 0`、両方の枝。 -/
def regionOk (b : TB) (v : VB) (D : Int) (r : TRegion) : Bool :=
  let B := List.zipWith Iv.mk r.lo r.hi
  signOk b B D && choiceOk b v B D 1 r.cp && choiceOk b v B D (-1) r.cm

end PackLean.NS5L.Core5h
