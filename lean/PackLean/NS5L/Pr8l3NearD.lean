import PackLean.NS5L.Pr8l3NearCore
import PackLean.NS5L.Pr3l1NearD

/-!
# NS5L 段 4：pr8l3 の近傍の管の型の検査のデータと受理（整数だけ、Mathlib なし、2026-12-06）

設計 `plan/NS5L_design.md` 28 節。下見 `pp/newsolids/ns5l/s4_local_probe.py pr8l3 --kth -180`（浮動小数）で
根の 4 領域がそのまま受理された（割らずに 4 箱）。選び方は `s4_local_choices.py`。

* 四元数の部分は pr3 の `Pr3l1NearD.tb`（分母 `C = 10³⁰`、`Zc = 1 − √2`）。
* `S = (4 + 3√2)/2`、`K = 1 + √2` の外向きの区間（分母 `C`、mpmath 60 桁）。
* 箱（分母 `D = 1000`、変数 `(z, ρ, θ₁, θ₂)`）は pr3 と同じ：`|z| ≤ 1/20`、`0 ≤ ρ ≤ 52/1000`。
* 選び方（頂点の番号 `2k + t`）：軸 0 は `k = 4`（8・9）、軸 1 は `k = 3`（6・7）の上か下、
  軸 2 は枝 `σ₂ = +1` で下の 7、`σ₂ = −1` で上の 6。
* カーネルの `decide` は 1 本の定理にまとめると山が 35 GB を超えた（12/06 19:07 に止めた）ので、
  領域ごとに符号 1 本・選び方 2 本の計 12 本に分けた（カーネルの覚えは定理ごとに捨てられる）。
-/

namespace PackLean.NS5L.Pr8l3NearD

open PackLean.NS5L.Core

def S8 : Iv := ⟨4121320343559642573202533086314, 4121320343559642573202533086315⟩
def K8 : Iv := ⟨2414213562373095048801688724209, 2414213562373095048801688724210⟩

def D : Int := 1000

/-- 4 領域：`(軸, 符号)` = `(0, −1)`・`(0, +1)`・`(1, −1)`・`(1, +1)`（pr3 と同じ順）。 -/
def r0 : TRegion := ⟨[-50, 0, -1000, -1000], [50, 52, -1000, 1000], ⟨9, 6, 7⟩, ⟨9, 6, 6⟩⟩
def r1 : TRegion := ⟨[-50, 0, 1000, -1000], [50, 52, 1000, 1000], ⟨8, 7, 7⟩, ⟨8, 7, 6⟩⟩
def r2 : TRegion := ⟨[-50, 0, -1000, -1000], [50, 52, 1000, -1000], ⟨8, 6, 7⟩, ⟨8, 6, 6⟩⟩
def r3 : TRegion := ⟨[-50, 0, -1000, 1000], [50, 52, 1000, 1000], ⟨9, 7, 7⟩, ⟨9, 7, 6⟩⟩

def regions : List TRegion := [r0, r1, r2, r3]

/-- 箱の区間。 -/
def bx (r : TRegion) : List Iv := List.zipWith Iv.mk r.lo r.hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0s : Core8.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r0) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0p : Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r0) D 1 r0.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0m : Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r0) D (-1) r0.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1s : Core8.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r1) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1p : Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r1) D 1 r1.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1m : Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r1) D (-1) r1.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2s : Core8.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r2) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2p : Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r2) D 1 r2.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2m : Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r2) D (-1) r2.cm = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3s : Core8.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r3) D = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3p : Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r3) D 1 r3.cp = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3m : Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r3) D (-1) r3.cm = true := by decide +kernel

theorem reg0 : Core8.regionOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 D r0 = true := by
  show (Core8.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r0) D
    && Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r0) D 1 r0.cp
    && Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r0) D (-1) r0.cm) = true
  rw [ok0s, ok0p, ok0m]; rfl

theorem reg1 : Core8.regionOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 D r1 = true := by
  show (Core8.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r1) D
    && Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r1) D 1 r1.cp
    && Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r1) D (-1) r1.cm) = true
  rw [ok1s, ok1p, ok1m]; rfl

theorem reg2 : Core8.regionOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 D r2 = true := by
  show (Core8.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r2) D
    && Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r2) D 1 r2.cp
    && Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r2) D (-1) r2.cm) = true
  rw [ok2s, ok2p, ok2m]; rfl

theorem reg3 : Core8.regionOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 D r3 = true := by
  show (Core8.signOk PackLean.NS5L.Pr3l1NearD.tb (bx r3) D
    && Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r3) D 1 r3.cp
    && Core8.choiceOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 (bx r3) D (-1) r3.cm) = true
  rw [ok3s, ok3p, ok3m]; rfl

/-- 4 領域とも受理。 -/
theorem regions_ok : regions.all (Core8.regionOk PackLean.NS5L.Pr3l1NearD.tb S8 K8 D) = true := by
  simp only [regions, List.all_cons, List.all_nil, reg0, reg1, reg2, reg3, Bool.and_self]

end PackLean.NS5L.Pr8l3NearD
