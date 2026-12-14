import PackLean.NS5L.Pr6l2NearCore
import PackLean.NS5L.Pr3l1NearD

/-!
# NS5L 段 4：pr6l2 の近傍の管の型の検査のデータと受理（整数だけ、Mathlib なし、2026-12-06）

設計 `plan/NS5L_design.md` 30 節（29 節の pr6l3 の写し）。下見 `pp/newsolids/ns5l/s4_local_probe.py pr6l2 --kth -180`（浮動小数）で
根の 4 領域がそのまま受理されたが、整数の検査では軸 0 の 2 領域が受理されず θ₂ で半分に割った（6 箱、面 0 だけ）。選び方は `s4_local_choices.py pr6l2 --kth -180`。

* 四元数の部分は pr3 の `Pr3l1NearD.tb`（分母 `C = 10³⁰`、`Zc = 1 − √2`）。
* `S = (√2 + 2√6)/2`、`K = √3` の外向きの区間（分母 `C`、mpmath 60 桁）。
* 箱（分母 `D = 1000`、変数 `(z, ρ, θ₁, θ₂)`）は pr3 と同じ：`|z| ≤ 1/20`、`0 ≤ ρ ≤ 52/1000`。
* 選び方（頂点の番号 `2k + t`）：軸 0 は `k = 3`（6・7）、軸 1 は `k = 2`（4・5）の上か下、
  軸 2 は枝 `σ₂ = +1` で下の 5、`σ₂ = −1` で上の 4。
* pr8l3 と同じく、カーネルの `decide` は領域ごとに符号 1 本・選び方 2 本の計 18 本に分けた（28.2 節）。
-/

namespace PackLean.NS5L.Pr6l2NearD

open PackLean.NS5L.Core

def S6 : Iv := ⟨3156596523969725622598128436810, 3156596523969725622598128436811⟩
def K6 : Iv := ⟨1732050807568877293527446341505, 1732050807568877293527446341506⟩

def D : Int := 1000

/-- 6 領域：`(軸, 符号)` = `(0, −1)`・`(0, +1)` はそれぞれ θ₂ の正負で 2 つ（a：`θ₂ ≤ 0`、b：`θ₂ ≥ 0`）に割り、
`(1, −1)`・`(1, +1)` は pr3 と同じ。割らない `(0, ±1)` は `H` の上限が `+0.016` で受理されない（12/07、設計 36 節）。 -/
def r0a : TRegion := ⟨[-50, 0, -1000, -1000], [50, 52, -1000, 0], ⟨7, 4, 5⟩, ⟨7, 4, 4⟩⟩
def r0b : TRegion := ⟨[-50, 0, -1000, 0], [50, 52, -1000, 1000], ⟨7, 4, 5⟩, ⟨7, 4, 4⟩⟩
def r1a : TRegion := ⟨[-50, 0, 1000, -1000], [50, 52, 1000, 0], ⟨6, 5, 5⟩, ⟨6, 5, 4⟩⟩
def r1b : TRegion := ⟨[-50, 0, 1000, 0], [50, 52, 1000, 1000], ⟨6, 5, 5⟩, ⟨6, 5, 4⟩⟩
def r2 : TRegion := ⟨[-50, 0, -1000, -1000], [50, 52, 1000, -1000], ⟨6, 4, 5⟩, ⟨6, 4, 4⟩⟩
def r3 : TRegion := ⟨[-50, 0, -1000, 1000], [50, 52, 1000, 1000], ⟨7, 5, 5⟩, ⟨7, 5, 4⟩⟩

def regions : List TRegion := [r0a, r0b, r1a, r1b, r2, r3]

/-- 箱の区間。 -/
def bx (r : TRegion) : List Iv := List.zipWith Iv.mk r.lo r.hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0as : Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r0a) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0ap : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0a) D 1 r0a.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0am : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0a) D (-1) r0a.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0bs : Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r0b) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0bp : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0b) D 1 r0b.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0bm : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0b) D (-1) r0b.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1as : Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r1a) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1ap : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1a) D 1 r1a.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1am : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1a) D (-1) r1a.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1bs : Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r1b) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1bp : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1b) D 1 r1b.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1bm : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1b) D (-1) r1b.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2s : Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r2) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2p : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r2) D 1 r2.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2m : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r2) D (-1) r2.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3s : Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r3) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3p : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r3) D 1 r3.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3m : Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r3) D (-1) r3.cm = true := by decide +kernel

theorem reg0a : Core62.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r0a = true := by
  show (Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r0a) D
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0a) D 1 r0a.cp
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0a) D (-1) r0a.cm) = true
  rw [ok0as, ok0ap, ok0am]; rfl

theorem reg0b : Core62.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r0b = true := by
  show (Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r0b) D
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0b) D 1 r0b.cp
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r0b) D (-1) r0b.cm) = true
  rw [ok0bs, ok0bp, ok0bm]; rfl

theorem reg1a : Core62.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r1a = true := by
  show (Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r1a) D
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1a) D 1 r1a.cp
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1a) D (-1) r1a.cm) = true
  rw [ok1as, ok1ap, ok1am]; rfl

theorem reg1b : Core62.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r1b = true := by
  show (Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r1b) D
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1b) D 1 r1b.cp
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r1b) D (-1) r1b.cm) = true
  rw [ok1bs, ok1bp, ok1bm]; rfl

theorem reg2 : Core62.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r2 = true := by
  show (Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r2) D
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r2) D 1 r2.cp
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r2) D (-1) r2.cm) = true
  rw [ok2s, ok2p, ok2m]; rfl

theorem reg3 : Core62.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D r3 = true := by
  show (Core62.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r3) D
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r3) D 1 r3.cp
    && Core62.choiceOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 (bx r3) D (-1) r3.cm) = true
  rw [ok3s, ok3p, ok3m]; rfl

/-- 6 領域とも受理。 -/
theorem regions_ok : regions.all (Core62.regionOk PackLean.NS5L.Pr3l1NearD.tb S6 K6 D) = true := by
  simp only [regions, List.all_cons, List.all_nil, reg0a, reg0b, reg1a, reg1b, reg2, reg3, Bool.and_self]

end PackLean.NS5L.Pr6l2NearD
