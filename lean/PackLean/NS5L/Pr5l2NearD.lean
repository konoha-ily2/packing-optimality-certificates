import PackLean.NS5L.Pr5l2NearCore

/-!
# NS5L 段 5：pr5l2 の近傍の管の型の検査のデータと受理（整数だけ、Mathlib なし、2026-12-07）

設計 `plan/NS5L_design.md` 37 節。

* 定数（分母 `C = 10³⁰`、mpmath 70 桁の外向きの区間）：`w = tan 18° = √(1 − 2√5/5)`、`Zc = −w`、
  `S = s* = (55 + 25√5) w/4 − (15 + 5√5)/4`、`K = 2·inr 5 = (2 + √5) w`、
  頂点 `2·(x, y)`：`k = 0` は `(K, 1)`、`k = 1` は `(−A1, φ)`、`k = 2` は `(−A2, 0)`、`k = 3` は `(−A1, −φ)`、`k = 4` は `(K, −1)`
  （`A1 = (1 + √5) w/2`、`A2 = (3 + √5) w`、`φ = (1 + √5)/2`）。
* 箱（分母 `D = 1000`、変数 `(z, ρ, θ₁, θ₂)`）：`u = 0` の式が V 字（`z ≥ 0` では軸 0 の頂点が `k = 2`、`z ≤ 0` では `k = 3`）
  なので `z` の符号で分け、軸 0 の領域は自由な角 `θ₂` を半分に割る（割らないと `z ≥ 0` の側で `H` の上限が +0.04）。計 12 領域。
  名前は `p`（`z ≥ 0`）・`n`（`z ≤ 0`）と番号 0〜5：0・1 は `θ₁ = −1`（`θ₂ ≤ 0`・`≥ 0`）、2・3 は `θ₁ = +1`、4 は `θ₂ = −1`、5 は `θ₂ = +1`。
* 選び方（頂点の番号 `2k + t`）：軸 1 は `k = 1`（2・3）の上か下、軸 2 は枝ごとに `H` の上限が最小のもの
  （作業用の下見、単項式ごとの区間で −0.48〜−5.8）。
* カーネルの `decide` は領域ごとに符号 1 本・選び方 2 本の計 36 本に分けた（28.2 節）。
-/

namespace PackLean.NS5L.Pr5l2NearD

open PackLean.NS5L.Core

/-- `q* = (1, 0, 0, Zc)`、`Zc = −tan 18°`。`S`・`R` の欄は使わない（pr3 用）。 -/
def tb : TB where
  C := 1000000000000000000000000000000
  Zc := ⟨-324919696232906326155871412216, -324919696232906326155871412215⟩
  S := ⟨0, 0⟩
  R := ⟨0, 0⟩

def S5 : Iv := ⟨2463451651361230400978432066297, 2463451651361230400978432066298⟩
def K5 : Iv := ⟨1376381920471173538207209581910, 1376381920471173538207209581911⟩
def A1 : Iv := ⟨525731112119133606025669084847, 525731112119133606025669084848⟩
def A2 : Iv := ⟨1701301616704079864363080994126, 1701301616704079864363080994127⟩
def Ph : Iv := ⟨1618033988749894848204586834365, 1618033988749894848204586834366⟩
def one : Iv := ⟨1000000000000000000000000000000, 1000000000000000000000000000000⟩

def vX : Nat → Iv
  | 0 => K5
  | 1 => ivNeg A1
  | 2 => ivNeg A2
  | 3 => ivNeg A1
  | _ => K5

def vY : Nat → Iv
  | 0 => one
  | 1 => Ph
  | 2 => ⟨0, 0⟩
  | 3 => ivNeg Ph
  | _ => ivNeg one

def vb : Core5.VB := ⟨S5, K5, vX, vY, 2⟩

def D : Int := 1000

def rp0 : TRegion := ⟨[0, 0, -1000, -1000], [50, 52, -1000, 0], ⟨5, 2, 3⟩, ⟨5, 2, 2⟩⟩
def rp1 : TRegion := ⟨[0, 0, -1000, 0], [50, 52, -1000, 1000], ⟨5, 2, 7⟩, ⟨5, 2, 6⟩⟩
def rp2 : TRegion := ⟨[0, 0, 1000, -1000], [50, 52, 1000, 0], ⟨4, 3, 7⟩, ⟨4, 3, 6⟩⟩
def rp3 : TRegion := ⟨[0, 0, 1000, 0], [50, 52, 1000, 1000], ⟨4, 3, 3⟩, ⟨4, 3, 2⟩⟩
def rp4 : TRegion := ⟨[0, 0, -1000, -1000], [50, 52, 1000, -1000], ⟨4, 2, 5⟩, ⟨4, 2, 4⟩⟩
def rp5 : TRegion := ⟨[0, 0, -1000, 1000], [50, 52, 1000, 1000], ⟨5, 3, 5⟩, ⟨5, 3, 4⟩⟩
def rn0 : TRegion := ⟨[-50, 0, -1000, -1000], [0, 52, -1000, 0], ⟨7, 2, 3⟩, ⟨7, 2, 2⟩⟩
def rn1 : TRegion := ⟨[-50, 0, -1000, 0], [0, 52, -1000, 1000], ⟨7, 2, 7⟩, ⟨7, 2, 6⟩⟩
def rn2 : TRegion := ⟨[-50, 0, 1000, -1000], [0, 52, 1000, 0], ⟨6, 3, 7⟩, ⟨6, 3, 6⟩⟩
def rn3 : TRegion := ⟨[-50, 0, 1000, 0], [0, 52, 1000, 1000], ⟨6, 3, 3⟩, ⟨6, 3, 2⟩⟩
def rn4 : TRegion := ⟨[-50, 0, -1000, -1000], [0, 52, 1000, -1000], ⟨6, 2, 5⟩, ⟨6, 2, 4⟩⟩
def rn5 : TRegion := ⟨[-50, 0, -1000, 1000], [0, 52, 1000, 1000], ⟨7, 3, 5⟩, ⟨7, 3, 4⟩⟩

def regions : List TRegion := [rp0, rp1, rp2, rp3, rp4, rp5, rn0, rn1, rn2, rn3, rn4, rn5]

/-- 箱の区間。 -/
def bx (r : TRegion) : List Iv := List.zipWith Iv.mk r.lo r.hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp0s : Core5.signOk tb (bx rp0) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp0p : Core5.choiceOk tb vb (bx rp0) D 1 rp0.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp0m : Core5.choiceOk tb vb (bx rp0) D (-1) rp0.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp1s : Core5.signOk tb (bx rp1) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp1p : Core5.choiceOk tb vb (bx rp1) D 1 rp1.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp1m : Core5.choiceOk tb vb (bx rp1) D (-1) rp1.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp2s : Core5.signOk tb (bx rp2) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp2p : Core5.choiceOk tb vb (bx rp2) D 1 rp2.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp2m : Core5.choiceOk tb vb (bx rp2) D (-1) rp2.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp3s : Core5.signOk tb (bx rp3) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp3p : Core5.choiceOk tb vb (bx rp3) D 1 rp3.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp3m : Core5.choiceOk tb vb (bx rp3) D (-1) rp3.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp4s : Core5.signOk tb (bx rp4) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp4p : Core5.choiceOk tb vb (bx rp4) D 1 rp4.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp4m : Core5.choiceOk tb vb (bx rp4) D (-1) rp4.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp5s : Core5.signOk tb (bx rp5) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp5p : Core5.choiceOk tb vb (bx rp5) D 1 rp5.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp5m : Core5.choiceOk tb vb (bx rp5) D (-1) rp5.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn0s : Core5.signOk tb (bx rn0) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn0p : Core5.choiceOk tb vb (bx rn0) D 1 rn0.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn0m : Core5.choiceOk tb vb (bx rn0) D (-1) rn0.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn1s : Core5.signOk tb (bx rn1) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn1p : Core5.choiceOk tb vb (bx rn1) D 1 rn1.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn1m : Core5.choiceOk tb vb (bx rn1) D (-1) rn1.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn2s : Core5.signOk tb (bx rn2) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn2p : Core5.choiceOk tb vb (bx rn2) D 1 rn2.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn2m : Core5.choiceOk tb vb (bx rn2) D (-1) rn2.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn3s : Core5.signOk tb (bx rn3) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn3p : Core5.choiceOk tb vb (bx rn3) D 1 rn3.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn3m : Core5.choiceOk tb vb (bx rn3) D (-1) rn3.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn4s : Core5.signOk tb (bx rn4) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn4p : Core5.choiceOk tb vb (bx rn4) D 1 rn4.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn4m : Core5.choiceOk tb vb (bx rn4) D (-1) rn4.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn5s : Core5.signOk tb (bx rn5) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn5p : Core5.choiceOk tb vb (bx rn5) D 1 rn5.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn5m : Core5.choiceOk tb vb (bx rn5) D (-1) rn5.cm = true := by decide +kernel

theorem regp0 : Core5.regionOk tb vb D rp0 = true := by
  show (Core5.signOk tb (bx rp0) D && Core5.choiceOk tb vb (bx rp0) D 1 rp0.cp
    && Core5.choiceOk tb vb (bx rp0) D (-1) rp0.cm) = true
  rw [okp0s, okp0p, okp0m]; rfl

theorem regp1 : Core5.regionOk tb vb D rp1 = true := by
  show (Core5.signOk tb (bx rp1) D && Core5.choiceOk tb vb (bx rp1) D 1 rp1.cp
    && Core5.choiceOk tb vb (bx rp1) D (-1) rp1.cm) = true
  rw [okp1s, okp1p, okp1m]; rfl

theorem regp2 : Core5.regionOk tb vb D rp2 = true := by
  show (Core5.signOk tb (bx rp2) D && Core5.choiceOk tb vb (bx rp2) D 1 rp2.cp
    && Core5.choiceOk tb vb (bx rp2) D (-1) rp2.cm) = true
  rw [okp2s, okp2p, okp2m]; rfl

theorem regp3 : Core5.regionOk tb vb D rp3 = true := by
  show (Core5.signOk tb (bx rp3) D && Core5.choiceOk tb vb (bx rp3) D 1 rp3.cp
    && Core5.choiceOk tb vb (bx rp3) D (-1) rp3.cm) = true
  rw [okp3s, okp3p, okp3m]; rfl

theorem regp4 : Core5.regionOk tb vb D rp4 = true := by
  show (Core5.signOk tb (bx rp4) D && Core5.choiceOk tb vb (bx rp4) D 1 rp4.cp
    && Core5.choiceOk tb vb (bx rp4) D (-1) rp4.cm) = true
  rw [okp4s, okp4p, okp4m]; rfl

theorem regp5 : Core5.regionOk tb vb D rp5 = true := by
  show (Core5.signOk tb (bx rp5) D && Core5.choiceOk tb vb (bx rp5) D 1 rp5.cp
    && Core5.choiceOk tb vb (bx rp5) D (-1) rp5.cm) = true
  rw [okp5s, okp5p, okp5m]; rfl

theorem regn0 : Core5.regionOk tb vb D rn0 = true := by
  show (Core5.signOk tb (bx rn0) D && Core5.choiceOk tb vb (bx rn0) D 1 rn0.cp
    && Core5.choiceOk tb vb (bx rn0) D (-1) rn0.cm) = true
  rw [okn0s, okn0p, okn0m]; rfl

theorem regn1 : Core5.regionOk tb vb D rn1 = true := by
  show (Core5.signOk tb (bx rn1) D && Core5.choiceOk tb vb (bx rn1) D 1 rn1.cp
    && Core5.choiceOk tb vb (bx rn1) D (-1) rn1.cm) = true
  rw [okn1s, okn1p, okn1m]; rfl

theorem regn2 : Core5.regionOk tb vb D rn2 = true := by
  show (Core5.signOk tb (bx rn2) D && Core5.choiceOk tb vb (bx rn2) D 1 rn2.cp
    && Core5.choiceOk tb vb (bx rn2) D (-1) rn2.cm) = true
  rw [okn2s, okn2p, okn2m]; rfl

theorem regn3 : Core5.regionOk tb vb D rn3 = true := by
  show (Core5.signOk tb (bx rn3) D && Core5.choiceOk tb vb (bx rn3) D 1 rn3.cp
    && Core5.choiceOk tb vb (bx rn3) D (-1) rn3.cm) = true
  rw [okn3s, okn3p, okn3m]; rfl

theorem regn4 : Core5.regionOk tb vb D rn4 = true := by
  show (Core5.signOk tb (bx rn4) D && Core5.choiceOk tb vb (bx rn4) D 1 rn4.cp
    && Core5.choiceOk tb vb (bx rn4) D (-1) rn4.cm) = true
  rw [okn4s, okn4p, okn4m]; rfl

theorem regn5 : Core5.regionOk tb vb D rn5 = true := by
  show (Core5.signOk tb (bx rn5) D && Core5.choiceOk tb vb (bx rn5) D 1 rn5.cp
    && Core5.choiceOk tb vb (bx rn5) D (-1) rn5.cm) = true
  rw [okn5s, okn5p, okn5m]; rfl

end PackLean.NS5L.Pr5l2NearD
