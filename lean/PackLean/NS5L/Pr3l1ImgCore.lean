import PackLean.NS5L.Pr3ImgCore
import PackLean.NS5L.Pr3l1NearCore

/-!
# NS5L 段 4：pr3（三角柱 辺 1・長さ 1）の像の行列の検査（整数だけ、Mathlib なし、2026-12-06）

設計 `plan/NS5L_design.md` 26 節。`Pr3ImgCore`（pr3l3）の写しで、違いは 2 つ。

* `q* = (1, 0, 0, Zc)` は `Pr3l1NearD.tb` の区間（R* = Rz(−45°) は Lean の向きのまま）。
* 駒の対称は単位の四元数 `eₘ`（`m = 0…3` で 1・i・j・k）。面 0 の法線 `e₀` を `±e₀` へ移す駒の対称 `h` の
  `±h` のうち行列式 +1 のもの（`I`・`diag(1,−1,−1)`・`−diag(1,−1,1)`・`−diag(1,1,−1)`）の四元数。
  書き出しの駒の向きと Lean の向きが同じなので、`P ≈ p·I`（符号の組なし）。

検査：側面の木の近傍の葉 `N k` の行列 `L̃ₖ` が、正確な写像 `q' ↦ V = q̄* ⊗ G ⊗ q' ⊗ ēₘ` の正の倍に相対 10⁻⁶ で近い。
意味づけは `NS5L/Pr3l1Img.lean`。
-/

namespace PackLean.NS5L.Core

/-- `q* = (1, 0, 0, Zc)` の区間。 -/
def TB.qs (b : TB) : IQ := ⟨b.one, ⟨0, 0⟩, ⟨0, 0⟩, b.Zc⟩

/-- 単位の四元数 `eⱼ`。 -/
def TB.eu (b : TB) : Nat → IQ
  | 0 => iqInt b.C 1 0 0 0
  | 1 => iqInt b.C 0 1 0 0
  | 2 => iqInt b.C 0 0 1 0
  | _ => iqInt b.C 0 0 0 1

/-- 逆向きの列 `cⱼ = (Ḡ ⊗ (q* ⊗ eⱼ)) ⊗ ēₘ`。 -/
def colI1 (b : TB) (G : List Int) (m j : Nat) : IQ :=
  iqMul b.C
    (iqMul b.C (iqConj (iqInt b.C (G.getD 0 0) (G.getD 1 0) (G.getD 2 0) (G.getD 3 0)))
      (iqMul b.C b.qs (b.eu j)))
    (iqConj (b.eu m))

/-- `Pᵢⱼ = (L̃ の行 i)·cⱼ`。 -/
def pI1 (b : TB) (L G : List Int) (m i j : Nat) : Iv :=
  rowDot (L.getD (4 * i) 0) (L.getD (4 * i + 1) 0) (L.getD (4 * i + 2) 0) (L.getD (4 * i + 3) 0)
    (colI1 b G m j)

/-- 成分 1 つの検査：`|Pᵢⱼ − δᵢⱼ p| ≤ p/10⁶`（`p = P₀₀ ∈ [l00, h00]/C`）。 -/
def pEnt1 (l00 h00 : Int) (i j : Nat) (I : Iv) : Bool :=
  if i = j then decide (1000000 * (I.hi - l00) ≤ l00) && decide (1000000 * (h00 - I.lo) ≤ l00)
  else decide (1000000 * I.hi ≤ l00) && decide (-l00 ≤ 1000000 * I.lo)

/-- 像の行列の検査。 -/
def nearMatOk1 (b : TB) (L G : List Int) (m : Nat) : Bool :=
  decide (0 < (pI1 b L G m 0 0).lo) &&
    allBelow 4 (fun i => allBelow 4 (fun j =>
      pEnt1 (pI1 b L G m 0 0).lo (pI1 b L G m 0 0).hi i j (pI1 b L G m i j)))

/-- 像 1 つの検査。 -/
def imgOk1 (b : TB) (L G P : List Int) (m : Nat) : Bool :=
  decide (m < 4) && cubeOk G P && nearMatOk1 b L G m

/-- 像の表の検査（`n` 個）。 -/
def imgsOk1 (b : TB) (n : Nat) (Ls Gs Ps : List (List Int)) (ms : List Nat) : Bool :=
  allBelow n (fun k => imgOk1 b (Ls.getD k []) (Gs.getD k []) (Ps.getD k []) (ms.getD k 0))

end PackLean.NS5L.Core
