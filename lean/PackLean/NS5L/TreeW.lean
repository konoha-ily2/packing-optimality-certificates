import PackLean.NS5L.TreeSeg

/-!
# NS5L 段 5：幅の葉 W と近傍の葉 N を足した箱の木（pr3l3 の大域の木、整数だけ、2026-12-05）

設計 `plan/NS5L_design.md` 18.2 節。`Tree.lean`・`TreeSeg.lean` は直さない（直すと pr5・型 M の木を作り直す）。
字句は `Tree.Tok` に 2 つ足した写し `TokW`。葉 `D`・`F` の検査は `Tree.leafOk` をそのまま呼ぶ。
意味づけ（健全性）は `NS5L/TreeWSound.lean`。

* `W i p q`：幅の葉。`quadLo B (Σⱼ (p − q)ⱼ·N R i j − 2c·N) > 0`（`p`・`q` は `cfg.pts` の番号、`s0 = 2c/D`）。
  意味：箱の上の全部の回転で `(R(x_p − x_q))ᵢ > s0 ≥ s`、したがって駒は辺 `s` の容器に入らない。
* `N k`：近傍の葉。`cfg.nears` の `k` 番の 4×4 の整数の行列 `L`（行ごと 16 個）で `U = L q` の
  7 つの一次式 `U₀ > 0`・`rn U₀ ∓ rd Uᵢ > 0`（`i = 1, 2, 3`）が箱の上で正。意味：`q` を像 `k` の座標で
  表した `u = (U₁, U₂, U₃)/U₀` が `‖u‖∞ < rn/rd`（近傍の木の受け持ち）。
-/

namespace PackLean.NS5L.Core

/-- 字句（`Tok` に幅の葉 `W` と近傍の葉 `N` を足したもの）。 -/
inductive TokW where
  | S (a : Nat)
  | D (m : Nat)
  | F (e : List Int) (ix : List Nat)
  | W (i : Nat) (p q : Nat)
  | N (k : Nat)
deriving Repr

/-- 件ごとの定数：`Tree.Cfg` に、近傍の半径 `rn/rd` と像の行列（16 個ずつ）を足したもの。 -/
structure CfgW where
  base : Cfg
  rn : Int
  rd : Int
  nears : List (List Int)

/-- 一次式の 1 項 `c·x`（`x ∈ I`）の下界。 -/
def linTerm (c : Int) (I : Iv) : Int := if 0 ≤ c then c * I.lo else c * I.hi

/-- 一次式 `Σₐ cₐ qₐ` の、四元数の箱 `B` の上の下界。 -/
def linLo (B : Fin 4 → Iv) (c : Fin 4 → Int) : Int :=
  linTerm (c 0) (B 0) + linTerm (c 1) (B 1) + linTerm (c 2) (B 2) + linTerm (c 3) (B 3)

/-- 16 個の整数（行ごと）の行列の行 `i`。 -/
def nRow (L : List Int) (i : Nat) : Fin 4 → Int := fun a => L.getD (4 * i + a.val) 0

/-- 2 つの行の一次結合 `x r + y t`。 -/
def lc (x y : Int) (r t : Fin 4 → Int) : Fin 4 → Int := fun a => x * r a + y * t a

/-- 近傍の葉の検査（7 つの一次式の下界が正）。 -/
def nearOk (B : Fin 4 → Iv) (rn rd : Int) (L : List Int) : Bool :=
  decide (0 < linLo B (nRow L 0)) &&
    decide (0 < linLo B (lc rn (-rd) (nRow L 0) (nRow L 1))) &&
    decide (0 < linLo B (lc rn rd (nRow L 0) (nRow L 1))) &&
    decide (0 < linLo B (lc rn (-rd) (nRow L 0) (nRow L 2))) &&
    decide (0 < linLo B (lc rn rd (nRow L 0) (nRow L 2))) &&
    decide (0 < linLo B (lc rn (-rd) (nRow L 0) (nRow L 3))) &&
    decide (0 < linLo B (lc rn rd (nRow L 0) (nRow L 3)))

/-- 幅の 2 次式 `Σⱼ (p − q)ⱼ·N R i j − 2c·N` の項の並び。 -/
def widthTerms (c : Int) (P Q : Fin 3 → Int) (i : Fin 3) : List (Int × Fin 4 × Fin 4) :=
  sc (P 0 - Q 0) (rqTerms i 0) ++ sc (P 1 - Q 1) (rqTerms i 1) ++ sc (P 2 - Q 2) (rqTerms i 2) ++
    sc (-(2 * c)) nTerms

/-- 葉の検査（`S` は葉でない）。 -/
def leafOkW (cfg : CfgW) (b : UB) : TokW → Bool
  | .S _ => false
  | .D m => leafOk cfg.base b (.D m)
  | .F e ix => leafOk cfg.base b (.F e ix)
  | .W i p q =>
      if h : i < 3 then
        decide (0 < quadLo (qBox cfg.base.den b)
          (widthTerms cfg.base.c (ptOf cfg.base.pts p) (ptOf cfg.base.pts q) ⟨i, h⟩))
      else false
  | .N k => nearOk (qBox cfg.base.den b) cfg.rn cfg.rd (cfg.nears.getD k [])

/-- 1 歩。 -/
def stepW (cfg : CfgW) (s : St) (t : TokW) : St :=
  match s.stack with
  | [] => ⟨[], false⟩
  | b :: rest =>
      match t with
      | .S a => ⟨b.lower a :: b.upper a :: rest, s.ok⟩
      | t => ⟨rest, s.ok && leafOkW cfg b t⟩

/-- **木の検査**：根から字句の並びを歩いて、全部受理され、山が空になる。 -/
def runOkW (cfg : CfgW) (toks : List TokW) : Bool :=
  let s := toks.foldl (stepW cfg) ⟨[root cfg.base.den], true⟩
  s.ok && s.stack.isEmpty

/-! ## 区切り（`TreeSeg.lean` の写し） -/

theorem stepW_ok (cfg : CfgW) (st : List UB) (b : Bool) (t : TokW) :
    stepW cfg ⟨st, b⟩ t = ⟨(stepW cfg ⟨st, true⟩ t).stack, b && (stepW cfg ⟨st, true⟩ t).ok⟩ := by
  cases st with
  | nil => simp [stepW]
  | cons x rest =>
    cases t <;> simp [stepW]

/-- 区切りの検査：山 `S` から `toks` を歩いて全部受理、山が `S'`。 -/
def segOkW (cfg : CfgW) (S : List UB) (toks : List TokW) (S' : List UB) : Bool :=
  let r := toks.foldl (stepW cfg) ⟨S, true⟩
  r.ok && stkEq r.stack S'

theorem segOkW_spec {cfg : CfgW} {S S' : List UB} {toks : List TokW}
    (h : segOkW cfg S toks S' = true) : toks.foldl (stepW cfg) ⟨S, true⟩ = ⟨S', true⟩ := by
  simp only [segOkW, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e := stkEq_eq h2
  cases hr : toks.foldl (stepW cfg) ⟨S, true⟩ with
  | mk s o =>
    rw [hr] at h1 e
    simp only at h1 e
    rw [h1, e]

theorem segOkW_of_spec {cfg : CfgW} {S S' : List UB} {toks : List TokW}
    (h : toks.foldl (stepW cfg) ⟨S, true⟩ = ⟨S', true⟩) : segOkW cfg S toks S' = true := by
  have hs : ∀ s : List UB, stkEq s s = true := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih =>
      simp only [stkEq, ih, Bool.and_true]
      simp [ubEq]
  simp only [segOkW, h, Bool.true_and]
  exact hs S'

/-- 区切りをつなぐ。 -/
theorem segOkW_append {cfg : CfgW} {A B C : List UB} {t₁ t₂ : List TokW}
    (h₁ : segOkW cfg A t₁ B = true) (h₂ : segOkW cfg B t₂ C = true) :
    segOkW cfg A (t₁ ++ t₂) C = true := by
  apply segOkW_of_spec
  rw [List.foldl_append, segOkW_spec h₁, segOkW_spec h₂]

/-- 根の山から空の山までの区切りの検査は、木の検査。 -/
theorem runOkW_of_segOkW {cfg : CfgW} {toks : List TokW}
    (h : segOkW cfg [root cfg.base.den] toks [] = true) : runOkW cfg toks = true := by
  simp only [runOkW, segOkW_spec h]
  rfl

/-! ## 小さな試験 -/

-- 一次式 q₀ − q₁ を q₀ ∈ [4, 4]、q₁ ∈ [−1, 1] で：下界は 4 − 1 = 3。
example : linLo (fun a => if a = 0 then ⟨4, 4⟩ else ⟨-1, 1⟩) (nRow [1, -1, 0, 0] 0) = 3 := by
  decide +kernel

-- 単位の行列（像 = 単位元）、箱 q = (8, [−1,1]³)、ρ1 = 1/4：|uᵢ| ≤ 1 < 2 = 8/4 なので受理。
example : nearOk (fun a => if a = 0 then ⟨8, 8⟩ else ⟨-1, 1⟩) 1 4
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] = true := by decide +kernel

-- ρ1 = 1/16 なら 8/16 < 1 なので受理されない。
example : nearOk (fun a => if a = 0 then ⟨8, 8⟩ else ⟨-1, 1⟩) 1 16
    [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] = false := by decide +kernel

end PackLean.NS5L.Core
