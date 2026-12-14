import PackLean.NS5L.Pr6l3NearCore
import PackLean.NS5L.Pr3l1NearD

/-!
# NS5L 段 4：pr6l3 の近傍の管の型の検査のデータと受理（整数だけ、Mathlib なし、2026-12-06）

設計 `plan/NS5L_design.md` 29 節。下見 `pp/newsolids/ns5l/s4_local_probe.py pr6l3 --kth -180`（浮動小数）で
根の 4 領域がそのまま受理された（割らずに 4 箱、面 0 だけ）。選び方は `s4_local_choices.py pr6l3 --kth -180`。

* 四元数の部分は pr3 の `Pr3l1NearD.tb`（分母 `C = 10³⁰`、`Zc = 1 − √2`）。
* `S = (√2 + 2√6)/2`、`K = √3` の外向きの区間（分母 `C`、mpmath 60 桁）。
* 箱（分母 `D = 1000`、変数 `(z, ρ, θ₁, θ₂)`）は pr3 と同じ：`|z| ≤ 1/20`、`0 ≤ ρ ≤ 52/1000`。
* 選び方（頂点の番号 `2k + t`）：軸 0 は `k = 3`（6・7）、軸 1 は `k = 2`（4・5）の上か下、
  軸 2 は枝 `σ₂ = +1` で下の 5、`σ₂ = −1` で上の 4。
* pr8l3 と同じく、カーネルの `decide` は領域ごとに符号 1 本・選び方 2 本の計 12 本に分けた（28.2 節）。
-/

namespace PackLean.NS5L.Pr6l3NearD

open PackLean.NS5L.Core

def S6 : Iv := ⟨3156596523969725622598128436810, 3156596523969725622598128436811⟩
def K6 : Iv := ⟨1732050807568877293527446341505, 1732050807568877293527446341506⟩

def D : Int := 1000

/-- 4 領域：`(軸, 符号)` = `(0, −1)`・`(0, +1)`・`(1, −1)`・`(1, +1)`（pr3 と同じ順）。 -/
def r0 : TRegion := ⟨[-50, 0, -1000, -1000], [50, 52, -1000, 1000], ⟨7, 4, 5⟩, ⟨7, 4, 4⟩⟩
def r1 : TRegion := ⟨[-50, 0, 1000, -1000], [50, 52, 1000, 1000], ⟨6, 5, 5⟩, ⟨6, 5, 4⟩⟩
def r2 : TRegion := ⟨[-50, 0, -1000, -1000], [50, 52, 1000, -1000], ⟨6, 4, 5⟩, ⟨6, 4, 4⟩⟩
def r3 : TRegion := ⟨[-50, 0, -1000, 1000], [50, 52, 1000, 1000], ⟨7, 5, 5⟩, ⟨7, 5, 4⟩⟩

def regions : List TRegion := [r0, r1, r2, r3]

/-- 箱の区間。 -/
def bx (r : TRegion) : List Iv := List.zipWith Iv.mk r.lo r.hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0s : Core6.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r0) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0p : Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0) D 1 r0.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0m : Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0) D (-1) r0.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1s : Core6.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r1) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1p : Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1) D 1 r1.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1m : Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1) D (-1) r1.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2s : Core6.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r2) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2p : Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r2) D 1 r2.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2m : Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r2) D (-1) r2.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3s : Core6.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r3) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3p : Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r3) D 1 r3.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3m : Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r3) D (-1) r3.cm = true := by decide +kernel

theorem reg0 : Core6.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r0 = true := by
  show (Core6.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r0) D
    && Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0) D 1 r0.cp
    && Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0) D (-1) r0.cm) = true
  rw [ok0s, ok0p, ok0m]; rfl

theorem reg1 : Core6.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r1 = true := by
  show (Core6.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r1) D
    && Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1) D 1 r1.cp
    && Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1) D (-1) r1.cm) = true
  rw [ok1s, ok1p, ok1m]; rfl

theorem reg2 : Core6.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r2 = true := by
  show (Core6.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r2) D
    && Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r2) D 1 r2.cp
    && Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r2) D (-1) r2.cm) = true
  rw [ok2s, ok2p, ok2m]; rfl

theorem reg3 : Core6.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r3 = true := by
  show (Core6.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r3) D
    && Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r3) D 1 r3.cp
    && Core6.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r3) D (-1) r3.cm) = true
  rw [ok3s, ok3p, ok3m]; rfl

/-- 4 領域とも受理。 -/
theorem regions_ok : regions.all (Core6.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D) = true := by
  simp only [regions, List.all_cons, List.all_nil, reg0, reg1, reg2, reg3, Bool.and_self]

end PackLean.NS5L.Pr6l3NearD
