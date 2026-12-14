import PackLean.NS5L.Pr5l15NearCore

/-!
# NS5L 段 5：pr5l15 の近傍の管の型の検査のデータと受理（整数だけ、Mathlib なし、2026-12-07 夜、pr5l2 からの写し）

設計 `plan/NS5L_design.md` 38 節（37 節の pr5l2 の写し）。

* 定数（分母 `C = 10³⁰`、mpmath 70 桁の外向きの区間）：`w = tan 18° = √(1 − 2√5/5)`、`Zc = −w`、
  `S = s* = (55 + 25√5) w/4 − (15 + 5√5)/4`、`K = 2·inr 5 = (2 + √5) w`、
  頂点 `2·(x, y)`：`k = 0` は `(K, 1)`、`k = 1` は `(−A1, φ)`、`k = 2` は `(−A2, 0)`、`k = 3` は `(−A1, −φ)`、`k = 4` は `(K, −1)`
  （`A1 = (1 + √5) w/2`、`A2 = (3 + √5) w`、`φ = (1 + √5)/2`）。
* 箱（分母 `D = 1000`、変数 `(z, ρ, θ₁, θ₂)`）：`u = 0` の式が V 字（`z ≥ 0` では軸 0 の頂点が `k = 2`、`z ≤ 0` では `k = 3`）
  なので `z` の符号で分け、軸 0 の領域は自由な角 `θ₂` を半分に割る。長さ 3/2 では、そのうち 0・3 の領域の片方の枝で
  `H` の上限が正（+0.39〜+1.18）なので、0 は `θ₂ = −1/2`、3 は `θ₂ = +1/2` でもう半分に割る（`a`・`b`）。計 16 領域。
  名前は `p`（`z ≥ 0`）・`n`（`z ≤ 0`）と番号 0〜5：0・1 は `θ₁ = −1`（`θ₂ ≤ 0`・`≥ 0`）、2・3 は `θ₁ = +1`、4 は `θ₂ = −1`、5 は `θ₂ = +1`。
* 選び方（頂点の番号 `2k + t`）：軸 1 は `k = 1`（2・3）の上か下、軸 2 は枝ごとに `H` の上限が最小のもの
  （`pp/newsolids/ns5l/pr5_near_probe.py 3 2 --split`、単項式ごとの区間で -0.34〜-5.82）。
* カーネルの `decide` は領域ごとに符号 1 本・選び方 2 本の計 48 本に分けた（28.2 節）。
-/

namespace PackLean.NS5L.Pr5l15NearD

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

/-- `2·(頂点の z) = L = 3/2`（分母 `C`、1 点の区間）。 -/
def Lz : Iv := ⟨1500000000000000000000000000000, 1500000000000000000000000000000⟩

def vb : Core5h.VB := ⟨S5, K5, vX, vY, Lz⟩

def D : Int := 1000

def rp0a : TRegion := ⟨[0, 0, -1000, -1000], [50, 52, -1000, -500], ⟨4, 2, 3⟩, ⟨5, 2, 2⟩⟩
def rp0b : TRegion := ⟨[0, 0, -1000, -500], [50, 52, -1000, 0], ⟨5, 2, 3⟩, ⟨5, 2, 2⟩⟩
def rp1 : TRegion := ⟨[0, 0, -1000, 0], [50, 52, -1000, 1000], ⟨5, 2, 7⟩, ⟨5, 2, 6⟩⟩
def rp2 : TRegion := ⟨[0, 0, 1000, -1000], [50, 52, 1000, 0], ⟨4, 3, 7⟩, ⟨4, 3, 6⟩⟩
def rp3a : TRegion := ⟨[0, 0, 1000, 0], [50, 52, 1000, 500], ⟨4, 3, 3⟩, ⟨4, 3, 2⟩⟩
def rp3b : TRegion := ⟨[0, 0, 1000, 500], [50, 52, 1000, 1000], ⟨4, 3, 3⟩, ⟨5, 3, 2⟩⟩
def rp4 : TRegion := ⟨[0, 0, -1000, -1000], [50, 52, 1000, -1000], ⟨4, 2, 5⟩, ⟨4, 2, 4⟩⟩
def rp5 : TRegion := ⟨[0, 0, -1000, 1000], [50, 52, 1000, 1000], ⟨5, 3, 5⟩, ⟨5, 3, 4⟩⟩
def rn0a : TRegion := ⟨[-50, 0, -1000, -1000], [0, 52, -1000, -500], ⟨6, 2, 3⟩, ⟨7, 2, 2⟩⟩
def rn0b : TRegion := ⟨[-50, 0, -1000, -500], [0, 52, -1000, 0], ⟨7, 2, 3⟩, ⟨7, 2, 2⟩⟩
def rn1 : TRegion := ⟨[-50, 0, -1000, 0], [0, 52, -1000, 1000], ⟨7, 2, 7⟩, ⟨7, 2, 6⟩⟩
def rn2 : TRegion := ⟨[-50, 0, 1000, -1000], [0, 52, 1000, 0], ⟨6, 3, 7⟩, ⟨6, 3, 6⟩⟩
def rn3a : TRegion := ⟨[-50, 0, 1000, 0], [0, 52, 1000, 500], ⟨6, 3, 3⟩, ⟨6, 3, 2⟩⟩
def rn3b : TRegion := ⟨[-50, 0, 1000, 500], [0, 52, 1000, 1000], ⟨6, 3, 3⟩, ⟨7, 3, 2⟩⟩
def rn4 : TRegion := ⟨[-50, 0, -1000, -1000], [0, 52, 1000, -1000], ⟨6, 2, 5⟩, ⟨6, 2, 4⟩⟩
def rn5 : TRegion := ⟨[-50, 0, -1000, 1000], [0, 52, 1000, 1000], ⟨7, 3, 5⟩, ⟨7, 3, 4⟩⟩

def regions : List TRegion := [rp0a, rp0b, rp1, rp2, rp3a, rp3b, rp4, rp5, rn0a, rn0b, rn1, rn2, rn3a, rn3b, rn4, rn5]

/-- 箱の区間。 -/
def bx (r : TRegion) : List Iv := List.zipWith Iv.mk r.lo r.hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp0as : Core5h.signOk tb (bx rp0a) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp0ap : Core5h.choiceOk tb vb (bx rp0a) D 1 rp0a.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp0am : Core5h.choiceOk tb vb (bx rp0a) D (-1) rp0a.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp0bs : Core5h.signOk tb (bx rp0b) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp0bp : Core5h.choiceOk tb vb (bx rp0b) D 1 rp0b.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp0bm : Core5h.choiceOk tb vb (bx rp0b) D (-1) rp0b.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp1s : Core5h.signOk tb (bx rp1) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp1p : Core5h.choiceOk tb vb (bx rp1) D 1 rp1.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp1m : Core5h.choiceOk tb vb (bx rp1) D (-1) rp1.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp2s : Core5h.signOk tb (bx rp2) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp2p : Core5h.choiceOk tb vb (bx rp2) D 1 rp2.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp2m : Core5h.choiceOk tb vb (bx rp2) D (-1) rp2.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp3as : Core5h.signOk tb (bx rp3a) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp3ap : Core5h.choiceOk tb vb (bx rp3a) D 1 rp3a.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp3am : Core5h.choiceOk tb vb (bx rp3a) D (-1) rp3a.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp3bs : Core5h.signOk tb (bx rp3b) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp3bp : Core5h.choiceOk tb vb (bx rp3b) D 1 rp3b.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp3bm : Core5h.choiceOk tb vb (bx rp3b) D (-1) rp3b.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp4s : Core5h.signOk tb (bx rp4) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp4p : Core5h.choiceOk tb vb (bx rp4) D 1 rp4.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp4m : Core5h.choiceOk tb vb (bx rp4) D (-1) rp4.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp5s : Core5h.signOk tb (bx rp5) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp5p : Core5h.choiceOk tb vb (bx rp5) D 1 rp5.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okp5m : Core5h.choiceOk tb vb (bx rp5) D (-1) rp5.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn0as : Core5h.signOk tb (bx rn0a) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn0ap : Core5h.choiceOk tb vb (bx rn0a) D 1 rn0a.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn0am : Core5h.choiceOk tb vb (bx rn0a) D (-1) rn0a.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn0bs : Core5h.signOk tb (bx rn0b) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn0bp : Core5h.choiceOk tb vb (bx rn0b) D 1 rn0b.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn0bm : Core5h.choiceOk tb vb (bx rn0b) D (-1) rn0b.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn1s : Core5h.signOk tb (bx rn1) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn1p : Core5h.choiceOk tb vb (bx rn1) D 1 rn1.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn1m : Core5h.choiceOk tb vb (bx rn1) D (-1) rn1.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn2s : Core5h.signOk tb (bx rn2) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn2p : Core5h.choiceOk tb vb (bx rn2) D 1 rn2.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn2m : Core5h.choiceOk tb vb (bx rn2) D (-1) rn2.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn3as : Core5h.signOk tb (bx rn3a) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn3ap : Core5h.choiceOk tb vb (bx rn3a) D 1 rn3a.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn3am : Core5h.choiceOk tb vb (bx rn3a) D (-1) rn3a.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn3bs : Core5h.signOk tb (bx rn3b) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn3bp : Core5h.choiceOk tb vb (bx rn3b) D 1 rn3b.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn3bm : Core5h.choiceOk tb vb (bx rn3b) D (-1) rn3b.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn4s : Core5h.signOk tb (bx rn4) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn4p : Core5h.choiceOk tb vb (bx rn4) D 1 rn4.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn4m : Core5h.choiceOk tb vb (bx rn4) D (-1) rn4.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn5s : Core5h.signOk tb (bx rn5) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn5p : Core5h.choiceOk tb vb (bx rn5) D 1 rn5.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem okn5m : Core5h.choiceOk tb vb (bx rn5) D (-1) rn5.cm = true := by decide +kernel

theorem regp0a : Core5h.regionOk tb vb D rp0a = true := by
  show (Core5h.signOk tb (bx rp0a) D && Core5h.choiceOk tb vb (bx rp0a) D 1 rp0a.cp
    && Core5h.choiceOk tb vb (bx rp0a) D (-1) rp0a.cm) = true
  rw [okp0as, okp0ap, okp0am]; rfl

theorem regp0b : Core5h.regionOk tb vb D rp0b = true := by
  show (Core5h.signOk tb (bx rp0b) D && Core5h.choiceOk tb vb (bx rp0b) D 1 rp0b.cp
    && Core5h.choiceOk tb vb (bx rp0b) D (-1) rp0b.cm) = true
  rw [okp0bs, okp0bp, okp0bm]; rfl

theorem regp1 : Core5h.regionOk tb vb D rp1 = true := by
  show (Core5h.signOk tb (bx rp1) D && Core5h.choiceOk tb vb (bx rp1) D 1 rp1.cp
    && Core5h.choiceOk tb vb (bx rp1) D (-1) rp1.cm) = true
  rw [okp1s, okp1p, okp1m]; rfl

theorem regp2 : Core5h.regionOk tb vb D rp2 = true := by
  show (Core5h.signOk tb (bx rp2) D && Core5h.choiceOk tb vb (bx rp2) D 1 rp2.cp
    && Core5h.choiceOk tb vb (bx rp2) D (-1) rp2.cm) = true
  rw [okp2s, okp2p, okp2m]; rfl

theorem regp3a : Core5h.regionOk tb vb D rp3a = true := by
  show (Core5h.signOk tb (bx rp3a) D && Core5h.choiceOk tb vb (bx rp3a) D 1 rp3a.cp
    && Core5h.choiceOk tb vb (bx rp3a) D (-1) rp3a.cm) = true
  rw [okp3as, okp3ap, okp3am]; rfl

theorem regp3b : Core5h.regionOk tb vb D rp3b = true := by
  show (Core5h.signOk tb (bx rp3b) D && Core5h.choiceOk tb vb (bx rp3b) D 1 rp3b.cp
    && Core5h.choiceOk tb vb (bx rp3b) D (-1) rp3b.cm) = true
  rw [okp3bs, okp3bp, okp3bm]; rfl

theorem regp4 : Core5h.regionOk tb vb D rp4 = true := by
  show (Core5h.signOk tb (bx rp4) D && Core5h.choiceOk tb vb (bx rp4) D 1 rp4.cp
    && Core5h.choiceOk tb vb (bx rp4) D (-1) rp4.cm) = true
  rw [okp4s, okp4p, okp4m]; rfl

theorem regp5 : Core5h.regionOk tb vb D rp5 = true := by
  show (Core5h.signOk tb (bx rp5) D && Core5h.choiceOk tb vb (bx rp5) D 1 rp5.cp
    && Core5h.choiceOk tb vb (bx rp5) D (-1) rp5.cm) = true
  rw [okp5s, okp5p, okp5m]; rfl

theorem regn0a : Core5h.regionOk tb vb D rn0a = true := by
  show (Core5h.signOk tb (bx rn0a) D && Core5h.choiceOk tb vb (bx rn0a) D 1 rn0a.cp
    && Core5h.choiceOk tb vb (bx rn0a) D (-1) rn0a.cm) = true
  rw [okn0as, okn0ap, okn0am]; rfl

theorem regn0b : Core5h.regionOk tb vb D rn0b = true := by
  show (Core5h.signOk tb (bx rn0b) D && Core5h.choiceOk tb vb (bx rn0b) D 1 rn0b.cp
    && Core5h.choiceOk tb vb (bx rn0b) D (-1) rn0b.cm) = true
  rw [okn0bs, okn0bp, okn0bm]; rfl

theorem regn1 : Core5h.regionOk tb vb D rn1 = true := by
  show (Core5h.signOk tb (bx rn1) D && Core5h.choiceOk tb vb (bx rn1) D 1 rn1.cp
    && Core5h.choiceOk tb vb (bx rn1) D (-1) rn1.cm) = true
  rw [okn1s, okn1p, okn1m]; rfl

theorem regn2 : Core5h.regionOk tb vb D rn2 = true := by
  show (Core5h.signOk tb (bx rn2) D && Core5h.choiceOk tb vb (bx rn2) D 1 rn2.cp
    && Core5h.choiceOk tb vb (bx rn2) D (-1) rn2.cm) = true
  rw [okn2s, okn2p, okn2m]; rfl

theorem regn3a : Core5h.regionOk tb vb D rn3a = true := by
  show (Core5h.signOk tb (bx rn3a) D && Core5h.choiceOk tb vb (bx rn3a) D 1 rn3a.cp
    && Core5h.choiceOk tb vb (bx rn3a) D (-1) rn3a.cm) = true
  rw [okn3as, okn3ap, okn3am]; rfl

theorem regn3b : Core5h.regionOk tb vb D rn3b = true := by
  show (Core5h.signOk tb (bx rn3b) D && Core5h.choiceOk tb vb (bx rn3b) D 1 rn3b.cp
    && Core5h.choiceOk tb vb (bx rn3b) D (-1) rn3b.cm) = true
  rw [okn3bs, okn3bp, okn3bm]; rfl

theorem regn4 : Core5h.regionOk tb vb D rn4 = true := by
  show (Core5h.signOk tb (bx rn4) D && Core5h.choiceOk tb vb (bx rn4) D 1 rn4.cp
    && Core5h.choiceOk tb vb (bx rn4) D (-1) rn4.cm) = true
  rw [okn4s, okn4p, okn4m]; rfl

theorem regn5 : Core5h.regionOk tb vb D rn5 = true := by
  show (Core5h.signOk tb (bx rn5) D && Core5h.choiceOk tb vb (bx rn5) D 1 rn5.cp
    && Core5h.choiceOk tb vb (bx rn5) D (-1) rn5.cm) = true
  rw [okn5s, okn5p, okn5m]; rfl

end PackLean.NS5L.Pr5l15NearD
