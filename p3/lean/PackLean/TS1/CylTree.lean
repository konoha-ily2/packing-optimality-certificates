/-!
# TS1A2：円柱の側面の主張の木（計算の部分、整数だけ、Mathlib なし、2026-12-06）

設計 `plan/TS1_theory_map.md` 14 節。Python の写しは `pp/ts1/ts1a2_lean_mirror.py`（同じ規則・同じ数）。

主張（単位 ρ = 1、`r = L/ρ ∈ [1, 17/10]`）：向き `0 ≤ a₁ ≤ a₂ ≤ a₃`（単位）、
`Bᵢ = max(0, r − √(1−aᵢ²) − r aᵢ/2)` について、符号 `σ₁, σ₂ = ±1` のどれでも
`B₁² + B₂² + B₃² − (σ₁a₁B₁ + σ₂a₂B₂ + a₃B₃)² < 1`。

数は分母 `D = 2^40` の分子の整数。区間 `(lo, hi)` は実数 `x` を `lo ≤ D x ≤ hi` で表す。
積は `D` で割って外へ丸め、平方根は Newton の床（`isq`、結果を検査してから使う）。
木は `chk n b`：葉の判定 `leafOk b` で受理されるか、いちばん広い変数で 2 分して両方が受理される
（深さ `n` まで）。意味づけは `TS1/CylTreeSound.lean`。
-/

namespace PackLean.TS1

/-- 分母 `2^40`。 -/
def D : Int := 1099511627776

/-- 区間（分子の下端と上端）。 -/
abbrev Iv : Type := Int × Int

/-- 切り上げの割り算 `⌈a/D⌉`。 -/
def cdiv (a : Int) : Int := -((-a) / D)

def iadd (x y : Iv) : Iv := (x.1 + y.1, x.2 + y.2)
def isub (x y : Iv) : Iv := (x.1 - y.2, x.2 - y.1)
def ineg (x : Iv) : Iv := (-x.2, -x.1)

/-- 積（`D` で割って外へ丸める）。 -/
def imul (x y : Iv) : Iv :=
  (min (min (x.1 * y.1) (x.1 * y.2)) (min (x.2 * y.1) (x.2 * y.2)) / D,
    cdiv (max (max (x.1 * y.1) (x.1 * y.2)) (max (x.2 * y.1) (x.2 * y.2))))

/-- 2 乗。 -/
def isq2 (x : Iv) : Iv :=
  if 0 ≤ x.1 then (x.1 * x.1 / D, cdiv (x.2 * x.2))
  else if x.2 ≤ 0 then (x.2 * x.2 / D, cdiv (x.1 * x.1))
  else (0, cdiv (max (x.1 * x.1) (x.2 * x.2)))

/-- 0 で下を切る（`max(·, 0)`）。 -/
def iclip (x : Iv) : Iv := (max x.1 0, max x.2 0)

/-- 2 で割る（外へ丸める）。 -/
def ihalf (x : Iv) : Iv := (x.1 / 2, -((-x.2) / 2))

/-- Newton の反復（燃料つき）。 -/
def nw : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k + 1, n, x =>
    if x = 0 then 0 else
    if (x + n / x) / 2 < x then nw k n ((x + n / x) / 2) else x

/-- 床の平方根の候補（正しさは使う側で検査する）。 -/
def isq (n : Nat) : Nat := nw 200 n n

/-- 平方根の下端（検査 `s² ≤ n` に不合格なら 0）。 -/
def sqLo (n : Int) : Int := if isq n.toNat * isq n.toNat ≤ n.toNat then (isq n.toNat : Int) else 0

/-- 平方根の上端の候補 `s + 1`（検査は `sqHiOk`）。 -/
def sqHi (n : Int) : Int := ((isq n.toNat + 1 : Nat) : Int)

/-- 上端の検査 `n < (s+1)²`。 -/
def sqHiOk (n : Int) : Bool := decide (n.toNat < (isq n.toNat + 1) * (isq n.toNat + 1))

/-- `√` の区間：`x` の値が `[lo/D, hi/D]` なら `√` の値は `[sqLo(D lo)/D, sqHi(D hi)/D]`。 -/
def isqrt (x : Iv) : Iv := (sqLo (D * x.1), sqHi (D * x.2))

/-- `isqrt` の上端の検査。 -/
def isqrtOk (x : Iv) : Bool := sqHiOk (D * x.2)

/-- 箱 `(a₁, a₂, r)`。 -/
abbrev Box : Type := Iv × Iv × Iv

/-- 符号 `σ` ごとの値の判定：`F` の上端 `< D`。 -/
def fSig (NB T : Iv) : Bool := decide ((isub NB (isq2 T)).2 < D)

/-- `Bᵢ` の区間。 -/
def bI (R U A : Iv) : Iv := iclip (isub R (iadd U (ihalf (imul R A))))

/-- 値の部分（区間はもう `a₁ ≤ a₂` で締めてある）。`a₃` の区間が `a₂` より下なら領域の外で受理、
そうでなければ 4 つの符号で `F < 1`。 -/
def fOk (A1 A2 R : Iv) : Bool :=
  let S1 := isq2 A1
  let S2 := isq2 A2
  let S12 := iadd S1 S2
  let A3r := isqrt (isub (D, D) S12)
  let A3 : Iv := (max A3r.1 A2.1, max A3r.2 A2.1)
  let B1 := bI R (isqrt (isub (D, D) S1)) A1
  let B2 := bI R (isqrt (isub (D, D) S2)) A2
  let B3 := bI R (isqrt S12) A3
  let NB := iadd (iadd (isq2 B1) (isq2 B2)) (isq2 B3)
  let P1 := imul A1 B1
  let P2 := imul A2 B2
  let P3 := imul A3 B3
  isqrtOk (isub (D, D) S12) &&
    (decide (A3r.2 < A2.1) ||
      (isqrtOk (isub (D, D) S1) && isqrtOk (isub (D, D) S2) && isqrtOk S12 &&
        fSig NB (iadd (iadd P1 P2) P3) && fSig NB (iadd (iadd (ineg P1) P2) P3) &&
        fSig NB (iadd (iadd P1 (ineg P2)) P3) && fSig NB (iadd (iadd (ineg P1) (ineg P2)) P3)))

/-- 葉の判定：領域 `a₁ ≤ a₂ ≤ a₃` の外（`a₁ > a₂`、または `a₁² + 2a₂² > 1`）か、値の部分で受理。
領域の中では `a₁ ≤ a₂` で区間を締めてから値を見る。 -/
def leafOk (b : Box) : Bool :=
  decide (b.2.1.2 < b.1.1) || decide (D < (isq2 b.1).1 + 2 * (isq2 b.2.1).1) ||
    fOk (b.1.1, min b.1.2 b.2.1.2) (max b.2.1.1 b.1.1, b.2.1.2) b.2.2

/-- いちばん広い変数で 2 分する。 -/
def split (b : Box) : Box × Box :=
  if b.2.1.2 - b.2.1.1 ≤ b.1.2 - b.1.1 ∧ b.2.2.2 - b.2.2.1 ≤ b.1.2 - b.1.1 then
    (((b.1.1, (b.1.1 + b.1.2) / 2), b.2.1, b.2.2), (((b.1.1 + b.1.2) / 2, b.1.2), b.2.1, b.2.2))
  else if b.2.2.2 - b.2.2.1 ≤ b.2.1.2 - b.2.1.1 then
    ((b.1, (b.2.1.1, (b.2.1.1 + b.2.1.2) / 2), b.2.2), (b.1, ((b.2.1.1 + b.2.1.2) / 2, b.2.1.2), b.2.2))
  else
    ((b.1, b.2.1, (b.2.2.1, (b.2.2.1 + b.2.2.2) / 2)), (b.1, b.2.1, ((b.2.2.1 + b.2.2.2) / 2, b.2.2.2)))

/-- 木：葉の判定で受理されるか、2 分して両方が受理される。 -/
def chk : Nat → Box → Bool
  | 0, b => leafOk b
  | n + 1, b => leafOk b || (chk n (split b).1 && chk n (split b).2)

/-- 根の箱：`a₁ ∈ [0, 0.5774]`（`≥ 1/√3`）、`a₂ ∈ [0, 0.7072]`（`≥ 1/√2`）、`r ∈ [1, ⌈1.70 D⌉/D]`。 -/
def root : Box :=
  ((0, 634858013878), (0, 777574623164), (1099511627776, 1869169767220))

/-- 1 歩のつなぎ：2 分の結果を literal で受け、子の受理から親の受理（`TS1/CylTreeK.lean` で使う）。
カーネルは 2 分を重ねた途中の箱を共有しないので、木を 1 本の `decide +kernel` にすると山が大きい
（上の端 1.70・深さ 24・節 2883 で 16 GB、TS1A3）。 -/
theorem chk_glue {n : Nat} {b l r : Box} (hs : split b = (l, r)) (hl : chk n l = true)
    (hr : chk n r = true) : chk (n + 1) b = true := by
  simp only [chk, hs, hl, hr, Bool.and_self, Bool.or_true]

/-- 葉はどの深さでも受理。 -/
theorem chk_leaf {n : Nat} {b : Box} (h : leafOk b = true) : chk n b = true := by
  cases n <;> simp only [chk, h, Bool.true_or]

end PackLean.TS1
