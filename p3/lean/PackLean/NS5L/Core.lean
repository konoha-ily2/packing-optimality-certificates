/-!
# NS5L 段 1：側面の葉 F の検査（案 B の Core、整数だけ、2026-12-02）

設計 `plan/NS5L_design.md` 3 節 案 B。Mathlib は使わない（`Int` と `Bool` だけ。`decide +kernel` で評価する）。
意味づけ（健全性）は `NS5L/FaceSound.lean`。

数はみな共通の分母 `D > 0`（書き出しでは `2^k` の予定）の分子の整数で渡す。核の `Rat` は
`decide +kernel` で簡約が止まった（12/02 の試し、`Rat` の和の `.num` で止まる）ので使わない。

面の葉 F（代表の面 0、法線 `β = e₀`、高さ `h/D`）：回転 `R` の成分の区間 `D·R i j ∈ [lo, hi]` と、
軸ごとの 2 つの点 `vp i / D`（`bᵢ = R i 0 ≥ 0` のとき使う）・`vm i / D`（`bᵢ < 0` のとき使う）、
`c = D·s0/2` から、`s0/2·Σ|bᵢ| + Σ bᵢ (R vᵢ)ᵢ` の `D³` 倍の上界を区間の演算で求め、`< h·D²` を見る。

* `bᵢ ≥ 0` の側：`bᵢ (s0/2 + (R vp)ᵢ)` を `D bᵢ ∈ [max lo 0, max hi 0]` で上から。
* `bᵢ < 0` の側：`bᵢ ((R vm)ᵢ − s0/2)` を `D bᵢ ∈ [min lo 0, min hi 0]` で上から。
* 軸ごとに、符号が箱の上で定まればその側だけ、定まらなければ 2 つの上界の大きいほう（`termHi`）を
  足して比べる（`faceOk`）。

`bᵢ` の符号が箱の上で定まらない軸（設計 8 節の 1 つ目）は、この 2 つの側を両方とることで扱う。
-/

namespace PackLean.NS5L.Core

/-- 整数の区間 `[lo, hi]`（分母 `D` の分子）。 -/
structure Iv where
  lo : Int
  hi : Int
deriving Repr

/-- 区間の和。 -/
def Iv.add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- 区間に定数 `c` を掛ける（`c` の符号で端を入れ替える）。 -/
def Iv.scale (c : Int) (I : Iv) : Iv :=
  if 0 ≤ c then ⟨I.lo * c, I.hi * c⟩ else ⟨I.hi * c, I.lo * c⟩

/-- 区間を `c` だけずらす。 -/
def Iv.shift (c : Int) (I : Iv) : Iv := ⟨I.lo + c, I.hi + c⟩

/-- 区間の 0 以上の部分を含む区間（空なら `[0, 0]`）。 -/
def Iv.pos (I : Iv) : Iv := ⟨max I.lo 0, max I.hi 0⟩

/-- 区間の 0 以下の部分を含む区間（空なら `[0, 0]`）。 -/
def Iv.neg (I : Iv) : Iv := ⟨min I.lo 0, min I.hi 0⟩

/-- 区間の積の上界（4 つの角の最大）。 -/
def mulHi (I J : Iv) : Int :=
  max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))

/-- 回転の行 `r`（成分の区間）と点 `v` について `D²·(R v)ᵢ = Σⱼ (D R i j)·(v j)` の区間。 -/
def rowIv (r : Fin 3 → Iv) (v : Fin 3 → Int) : Iv :=
  ((r 0).scale (v 0)).add (((r 1).scale (v 1)).add ((r 2).scale (v 2)))

/-- 軸 1 本の項 `s0/2·|bᵢ| + bᵢ (R vᵢ)ᵢ` の `D³` 倍の上界（`bᵢ = R i 0`、符号で点を選ぶ。
`c = D·s0/2`）。 -/
def termHi (c D : Int) (r : Fin 3 → Iv) (vp vm : Fin 3 → Int) : Int :=
  if 0 < (r 0).lo then mulHi (r 0) ((rowIv r vp).shift (c * D))
  else if (r 0).hi < 0 then mulHi (r 0) ((rowIv r vm).shift (-(c * D)))
  else max (mulHi (r 0).pos ((rowIv r vp).shift (c * D)))
      (mulHi (r 0).neg ((rowIv r vm).shift (-(c * D))))

/-- **面の葉 F の検査**：3 軸の上界の和が面の高さの `D³` 倍 `h·D²` より小さい。 -/
def faceOk (c h D : Int) (R : Fin 3 → Fin 3 → Iv) (vp vm : Fin 3 → Fin 3 → Int) : Bool :=
  decide (termHi c D (R 0) (vp 0) (vm 0) + termHi c D (R 1) (vp 1) (vm 1)
    + termHi c D (R 2) (vp 2) (vm 2) < h * D * D)

/-! ## 四元数の箱の上の 2 次式の下界（回転の成分の区間を確かめる部品） -/

/-- 区間の積の下界（4 つの角の最小）。 -/
def mulLo (I J : Iv) : Int :=
  min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))

/-- 2 次式 `Σ C·q_a·q_b`（項の並び）の、四元数の箱 `B`（4 成分の区間）の上の下界。
`D·N R i j − lo·N ≥ 0` のような式（`N = |q|²`、`N R` の成分は q の 2 次式）をこれで確かめる予定。 -/
def quadLo (B : Fin 4 → Iv) : List (Int × Fin 4 × Fin 4) → Int
  | [] => 0
  | (C, a, b) :: t =>
      (if 0 ≤ C then C * mulLo (B a) (B b) else C * mulHi (B a) (B b)) + quadLo B t

/-- 項の並びの係数を `k` 倍する。 -/
def sc (k : Int) (T : List (Int × Fin 4 × Fin 4)) : List (Int × Fin 4 × Fin 4) :=
  T.map fun t => (k * t.1, t.2.1, t.2.2)

/-- `N = |q|²` の項の並び（`q = (w, x, y, z)` の番号 0〜3）。 -/
def nTerms : List (Int × Fin 4 × Fin 4) := [(1, 0, 0), (1, 1, 1), (1, 2, 2), (1, 3, 3)]

/-- `N·R i j`（四元数の回転の成分、`Formal/QuadSem.rqList` と同じ式）の項の並び（行・列の番号は自然数で）。 -/
def rqTermsN : Nat → Nat → List (Int × Fin 4 × Fin 4)
  | 0, 0 => [(1, 0, 0), (1, 1, 1), (-1, 2, 2), (-1, 3, 3)]
  | 0, 1 => [(2, 1, 2), (-2, 0, 3)]
  | 0, 2 => [(2, 1, 3), (2, 0, 2)]
  | 1, 0 => [(2, 1, 2), (2, 0, 3)]
  | 1, 1 => [(1, 0, 0), (1, 2, 2), (-1, 1, 1), (-1, 3, 3)]
  | 1, 2 => [(2, 2, 3), (-2, 0, 1)]
  | 2, 0 => [(2, 1, 3), (-2, 0, 2)]
  | 2, 1 => [(2, 2, 3), (2, 0, 1)]
  | _, _ => [(1, 0, 0), (1, 3, 3), (-1, 1, 1), (-1, 2, 2)]

/-- `N·R i j` の項の並び。 -/
def rqTerms (i j : Fin 3) : List (Int × Fin 4 × Fin 4) := rqTermsN i.val j.val

/-- 回転の成分の区間の確かめ：箱 `B` の上で `D·N R i j − lo·N ≥ 0` と `hi·N − D·N R i j ≥ 0`。
`N > 0` と合わせて `lo ≤ D R i j ≤ hi`。 -/
def entryOk (B : Fin 4 → Iv) (D lo hi : Int) (i j : Fin 3) : Bool :=
  decide (0 ≤ quadLo B (sc D (rqTerms i j) ++ sc (-lo) nTerms)) &&
    decide (0 ≤ quadLo B (sc hi nTerms ++ sc (-D) (rqTerms i j)))

/-! ## 小さな試験（単位行列、分母 D = 4。`bᵢ = R i 0` なので軸 0 の項だけが残る） -/

/-- 単位行列（`D = 4` の分子）を幅 0 の区間で。 -/
def idIv : Fin 3 → Fin 3 → Iv := fun i j => if i = j then ⟨4, 4⟩ else ⟨0, 0⟩

/-- 点 `(−1/2, 0, 0)`（`D = 4` の分子）。 -/
def ptA : Fin 3 → Int := fun j => if j = 0 then -2 else 0

-- R = I、点は全部 (−1/2, 0, 0)：軸 0 の項は s0/2 − 1/2。s0 = 1/2（c = 1）なら −1/4 < 0。
example : faceOk 1 0 4 idIv (fun _ => ptA) (fun _ => ptA) = true := by decide +kernel

-- s0 = 2（c = 4）なら 1 − 1/2 = 1/2 ≥ 0 なので受理されない。
example : faceOk 4 0 4 idIv (fun _ => ptA) (fun _ => ptA) = false := by decide +kernel

-- q₀² − q₁² を q₀ ∈ [1, 2]、q₁ ∈ [−1, 1] で：下界は 1 − 1 = 0。
example : quadLo (fun a => if a = 0 then ⟨1, 2⟩ else ⟨-1, 1⟩) [(1, 0, 0), (-1, 1, 1)] = 0 := by
  decide +kernel

end PackLean.NS5L.Core
