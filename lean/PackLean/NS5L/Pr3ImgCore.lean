import PackLean.NS5L.Pr3NearCore
import PackLean.NS5L.Tree

/-!
# NS5L 段 5：pr3l3 の像の行列の検査（L8、整数だけ、Mathlib なし、2026-12-05）

設計 `plan/NS5L_design.md` 22 節。側面の木の近傍の葉 `N k` の行列 `L̃ₖ`（浮動小数を 2⁴⁰ 倍して丸めた整数）が、
正確な写像 `q' ↦ V = q̄* ⊗ G ⊗ q' ⊗ Hₘ` の正の倍に、相対 10⁻⁶ で近いことを確かめる。

* `G`：立方体の回転の整数の四元数（`cubeOk`：`M(G) = |G|²·P`、`P` は `symOk`）。
* `Hₘ`（`m = 0…3`）：`(r, 0, 0, 1)`・`(0, r, −1, 0)`・`(0, 1, r, 0)`・`(−1, 0, 0, r)`（`r = √3`）。
  `Rz(60°)` の四元数 `(r, 0, 0, 1)` に単位 `1, i, j, k` を左から掛けたもの。
* 逆向きの列 `cⱼ = (Ḡ ⊗ (q* ⊗ eⱼ)) ⊗ H̄ₘ`（`q' = Σⱼ Vⱼ cⱼ / ν`、`ν = |q*|²|G|²|Hₘ|²`）と
  `Pᵢⱼ = (L̃ₖ の行 i)·cⱼ` の区間。`P ≈ p·diag(1, −1, −1, 1)`（`p = P₀₀ > 0`、誤差 `≤ p/10⁶`）を見る（`nearMatOk`）。
  符号 `(1, −1, −1, 1)` は、書き出しの駒の向き（Lean の `prism`）と NS5 の駒の向きが `Rz(π)` だけ違うため。

意味づけは `NS5L/Pr3Img.lean`。
-/

namespace PackLean.NS5L.Core

/-- 整数の四元数の回転の行列（正規化しない、行ごと 9 個）。 -/
def rotOfQ (g0 g1 g2 g3 : Int) : List Int :=
  [g0 * g0 + g1 * g1 - g2 * g2 - g3 * g3, 2 * (g1 * g2 - g0 * g3), 2 * (g1 * g3 + g0 * g2),
   2 * (g1 * g2 + g0 * g3), g0 * g0 + g2 * g2 - g1 * g1 - g3 * g3, 2 * (g2 * g3 - g0 * g1),
   2 * (g1 * g3 - g0 * g2), 2 * (g2 * g3 + g0 * g1), g0 * g0 + g3 * g3 - g1 * g1 - g2 * g2]

/-- `|G|²`。 -/
def normOfQ (G : List Int) : Int :=
  G.getD 0 0 * G.getD 0 0 + G.getD 1 0 * G.getD 1 0 + G.getD 2 0 * G.getD 2 0 + G.getD 3 0 * G.getD 3 0

/-- 立方体の回転 `P` が整数の四元数 `G` の回転。 -/
def cubeOk (G P : List Int) : Bool :=
  decide (0 < normOfQ G) && symOk P &&
    allBelow 9 (fun k =>
      decide ((rotOfQ (G.getD 0 0) (G.getD 1 0) (G.getD 2 0) (G.getD 3 0)).getD k 0
        = normOfQ G * P.getD k 0))

/-- `q* = (1, x, y, z)` の区間。 -/
def NB.qs (b : NB) : IQ := ⟨b.one, b.X, b.Y, b.Z⟩

/-- `Hₘ` の区間。 -/
def NB.hq (b : NB) : Nat → IQ
  | 0 => ⟨b.R, ⟨0, 0⟩, ⟨0, 0⟩, b.one⟩
  | 1 => ⟨⟨0, 0⟩, b.R, ivNeg b.one, ⟨0, 0⟩⟩
  | 2 => ⟨⟨0, 0⟩, b.one, b.R, ⟨0, 0⟩⟩
  | _ => ⟨ivNeg b.one, ⟨0, 0⟩, ⟨0, 0⟩, b.R⟩

/-- 単位の四元数 `eⱼ`。 -/
def NB.eq (b : NB) : Nat → IQ
  | 0 => iqInt b.C 1 0 0 0
  | 1 => iqInt b.C 0 1 0 0
  | 2 => iqInt b.C 0 0 1 0
  | _ => iqInt b.C 0 0 0 1

/-- 逆向きの列 `cⱼ = (Ḡ ⊗ (q* ⊗ eⱼ)) ⊗ H̄ₘ`。 -/
def colI (b : NB) (G : List Int) (m j : Nat) : IQ :=
  iqMul b.C
    (iqMul b.C (iqConj (iqInt b.C (G.getD 0 0) (G.getD 1 0) (G.getD 2 0) (G.getD 3 0)))
      (iqMul b.C b.qs (b.eq j)))
    (iqConj (b.hq m))

/-- `Pᵢⱼ = (L̃ の行 i)·cⱼ`。 -/
def pI (b : NB) (L G : List Int) (m i j : Nat) : Iv :=
  rowDot (L.getD (4 * i) 0) (L.getD (4 * i + 1) 0) (L.getD (4 * i + 2) 0) (L.getD (4 * i + 3) 0)
    (colI b G m j)

/-- 成分 1 つの検査：`|Pᵢⱼ − dᵢ δᵢⱼ p| ≤ p/10⁶`（`p = P₀₀ ∈ [l00, h00]/C`、`d = (1, −1, −1, 1)`）。 -/
def pEnt (l00 h00 : Int) (i j : Nat) (I : Iv) : Bool :=
  if i = j then
    (if i = 0 ∨ i = 3 then
      decide (1000000 * (I.hi - l00) ≤ l00) && decide (1000000 * (h00 - I.lo) ≤ l00)
    else decide (1000000 * (-I.lo - l00) ≤ l00) && decide (1000000 * (h00 + I.hi) ≤ l00))
  else decide (1000000 * I.hi ≤ l00) && decide (-l00 ≤ 1000000 * I.lo)

/-- 像の行列の検査。 -/
def nearMatOk (b : NB) (L G : List Int) (m : Nat) : Bool :=
  decide (0 < (pI b L G m 0 0).lo) &&
    allBelow 4 (fun i => allBelow 4 (fun j =>
      pEnt (pI b L G m 0 0).lo (pI b L G m 0 0).hi i j (pI b L G m i j)))

/-- 像 1 つの検査。 -/
def imgOk (b : NB) (L G P : List Int) (m : Nat) : Bool :=
  decide (m < 4) && cubeOk G P && nearMatOk b L G m

/-- 像の表の検査（`n` 個）。 -/
def imgsOk (b : NB) (n : Nat) (Ls Gs Ps : List (List Int)) (ms : List Nat) : Bool :=
  allBelow n (fun k => imgOk b (Ls.getD k []) (Gs.getD k []) (Ps.getD k []) (ms.getD k 0))

end PackLean.NS5L.Core
