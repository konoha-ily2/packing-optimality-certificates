import PackLean.NS5L.Pr3l1NearCore

/-!
# NS5L 段 4：pr8l3（八角柱 辺 1・長さ 3）の R* の近傍の管の型の検査（整数だけ、Mathlib なし、2026-12-06）

設計 `plan/NS5L_design.md` 28 節。pr3 の `Pr3l1NearCore` の写しで、四元数の部分（`TB` の `qW`…`nn`・`row`・`fA`）は
そのまま使う：pr8l3 の書き出しの `R* = Rz(−45°)`（面 0 が等号、Lean の向き）は pr3 と同じなので `Zc = 1 − √2`。
替えるのは頂点・`s*`・面の定数だけ。

**面 0 の式**（`2` 倍、`N²` の尺度）：`P = Σᵢ Aᵢ (σᵢ S N + (M V_{vᵢ})ᵢ) − K N²`。
`V_j = 2·(頂点 j)`、`j = 2k + t`（`k` は角 `(2k+1)π/8`、`t = 0` は上 `+3`・`t = 1` は下 `−3`）：
`(x, y) = (xa k · K + xb k, ya k · K + yb k)`、`K = 1 + √2`（`2·inr 8`）。`S = s* = (4 + 3√2)/2`。
四元数の部分は pr3 の `TB`（`Pr3l1NearD.tb`）そのもの、`S = s*`・`K` は別の引数（区間）。
八角形の頂点の座標はどれも `±K` か `±1` のどちらか（`xa`・`xb` の片方だけが 0 でない）なので、`lc` は `if` で片方だけ
計算する（行の多項式を二度作らない）。
-/

namespace PackLean.NS5L.Core8

open PackLean.NS5L.Core

/-- 頂点の座標の表（`2·(頂点)` の `x = xa·K + xb`、`y = ya·K + yb`）。 -/
def xa : Nat → Int | 0 => 1 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => 0 | 6 => 0 | _ => 1
def xb : Nat → Int | 0 => 0 | 1 => 1 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => -1 | 6 => 1 | _ => 0
def ya : Nat → Int | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => -1 | 6 => -1 | _ => 0
def yb : Nat → Int | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => -1 | 5 => 0 | 6 => 0 | _ => -1
def zc (j : Nat) : Int := if j % 2 = 0 then 3 else -3

/-- 座標 `a·K + c`（`a = 0` なら `c`）の倍：`a = 0` なら `c·p`、そうでなければ `a·K·p`。 -/
def lc (b : TB) (K : Iv) (a c : Int) (p : IP) : IP := if a = 0 then pScale c p else pScale a (pCmul b.C K p)

/-- `(M V_j)ᵢ`。 -/
def mv (b : TB) (K : Iv) (i j : Nat) : IP :=
  let r := b.row i
  pAdd (pAdd (lc b K (xa (j / 2)) (xb (j / 2)) r.1) (lc b K (ya (j / 2)) (yb (j / 2)) r.2.1)) (pScale (zc j) r.2.2)

/-- `σ S N`。 -/
def sn (b : TB) (S : Iv) (σ : Int) : IP := pScale σ (pCmul b.C S b.nn)

/-- 面 0 の式 `P = Σᵢ Aᵢ (σᵢ S N + (M V_{vᵢ})ᵢ) − K N²`。 -/
def fP (b : TB) (S K : Iv) (σ0 σ1 σ2 : Int) (v0 v1 v2 : Nat) : IP :=
  pSub (pAdd (pAdd (pMul b.C (b.fA 0) (pAdd (sn b S σ0) (mv b K 0 v0)))
      (pMul b.C (b.fA 1) (pAdd (sn b S σ1) (mv b K 1 v1))))
      (pMul b.C (b.fA 2) (pAdd (sn b S σ2) (mv b K 2 v2))))
    (pCmul b.C K (pMul b.C b.nn b.nn))

/-- 選び方 1 つの検査：`H < 0`（上限）。`u = 0` の部分は実数の側の閉じた式で 0 以下。 -/
def choiceOk (b : TB) (S K : Iv) (B : List Iv) (D : Int) (σ2 : Int) (c : TChoice) : Bool :=
  decide (ivHi B D (pH (fP b S K 1 (-1) σ2 c.v0 c.v1 c.v2)) < 0)

/-- 法線の符号の検査：`A₀ > 0`、`A₁ < 0`。 -/
def signOk (b : TB) (B : List Iv) (D : Int) : Bool :=
  decide (0 < ivLo B D (pFull (b.fA 0))) && decide (ivHi B D (pFull (b.fA 1)) < 0)

/-- 領域 1 つの検査：`A₀ > 0`、`A₁ < 0`、両方の枝。 -/
def regionOk (b : TB) (S K : Iv) (D : Int) (r : TRegion) : Bool :=
  let B := List.zipWith Iv.mk r.lo r.hi
  signOk b B D && choiceOk b S K B D 1 r.cp && choiceOk b S K B D (-1) r.cm

end PackLean.NS5L.Core8
