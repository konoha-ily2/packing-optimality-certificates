import PackLean.NS5L.TreeW

/-!
# NS5L：幅の葉 W と一次式の葉 T を足した箱の木（連続族の件 pr5l3・ap12 の大域の木、整数だけ、2026-12-07）

設計 `plan/NS5L_design.md` 31.4 節（課題 NS5Lp5）。`TreeW.lean` の写しで、近傍の葉 `N k` を一次式の葉 `T i k` に
替えたもの。`Tree.lean`・`TreeW.lean` は直さない（直すと今ある木を作り直す）。意味づけは `NS5L/TreeTSound.lean`。

* `T i k`：`cfg.lins` の `k` 番の行の並び（行は 4 個の整数 `[v₀, v₁, v₂, t]`）の全部の行で、箱の上の
  `quadLo B (Σⱼ vⱼ·N R i j − t·N) > 0`。意味：箱の上の全部の回転で `Σⱼ vⱼ R i j > t`。
  その一次式が成り立つ置き方は入らない、という件ごとの補題（幅の谷の補題、`Valley.lean`）と組で使う。
  空の並び（番号の書き違い）は受理しない。
-/

namespace PackLean.NS5L.Core

/-- 字句（`Tok` に幅の葉 `W` と一次式の葉 `T` を足したもの）。 -/
inductive TokT where
  | S (a : Nat)
  | D (m : Nat)
  | F (e : List Int) (ix : List Nat)
  | W (i : Nat) (p q : Nat)
  | T (i : Nat) (k : Nat)
deriving Repr

/-- 件ごとの定数：`Tree.Cfg` に、一次式の表（`lins[k]` は行 `[v₀, v₁, v₂, t]` の並び）を足したもの。 -/
structure CfgT where
  base : Cfg
  lins : List (List (List Int))

/-- 一次式の 2 次式 `Σⱼ vⱼ·N R i j − t·N` の項の並び（`row = [v₀, v₁, v₂, t]`）。 -/
def linTermsT (row : List Int) (i : Fin 3) : List (Int × Fin 4 × Fin 4) :=
  sc (row.getD 0 0) (rqTerms i 0) ++ sc (row.getD 1 0) (rqTerms i 1) ++ sc (row.getD 2 0) (rqTerms i 2) ++
    sc (-(row.getD 3 0)) nTerms

/-- 1 行の検査。 -/
def rowOkT (B : Fin 4 → Iv) (i : Fin 3) (row : List Int) : Bool :=
  decide (0 < quadLo B (linTermsT row i))

/-- 行の並びの検査（空は不受理）。 -/
def linsOkT (B : Fin 4 → Iv) (i : Fin 3) : List (List Int) → Bool
  | [] => false
  | r :: rs => (r :: rs).all (rowOkT B i)

/-- 葉の検査（`S` は葉でない）。 -/
def leafOkT (cfg : CfgT) (b : UB) : TokT → Bool
  | .S _ => false
  | .D m => leafOk cfg.base b (.D m)
  | .F e ix => leafOk cfg.base b (.F e ix)
  | .W i p q =>
      if h : i < 3 then
        decide (0 < quadLo (qBox cfg.base.den b)
          (widthTerms cfg.base.c (ptOf cfg.base.pts p) (ptOf cfg.base.pts q) ⟨i, h⟩))
      else false
  | .T i k =>
      if h : i < 3 then linsOkT (qBox cfg.base.den b) ⟨i, h⟩ (cfg.lins.getD k [])
      else false

/-- 1 歩。 -/
def stepT (cfg : CfgT) (s : St) (t : TokT) : St :=
  match s.stack with
  | [] => ⟨[], false⟩
  | b :: rest =>
      match t with
      | .S a => ⟨b.lower a :: b.upper a :: rest, s.ok⟩
      | t => ⟨rest, s.ok && leafOkT cfg b t⟩

/-- **木の検査**：根から字句の並びを歩いて、全部受理され、山が空になる。 -/
def runOkT (cfg : CfgT) (toks : List TokT) : Bool :=
  let s := toks.foldl (stepT cfg) ⟨[root cfg.base.den], true⟩
  s.ok && s.stack.isEmpty

/-! ## 区切り（`TreeSeg.lean` の写し） -/

theorem stepT_ok (cfg : CfgT) (st : List UB) (b : Bool) (t : TokT) :
    stepT cfg ⟨st, b⟩ t = ⟨(stepT cfg ⟨st, true⟩ t).stack, b && (stepT cfg ⟨st, true⟩ t).ok⟩ := by
  cases st with
  | nil => simp [stepT]
  | cons x rest =>
    cases t <;> simp [stepT]

/-- 区切りの検査：山 `S` から `toks` を歩いて全部受理、山が `S'`。 -/
def segOkT (cfg : CfgT) (S : List UB) (toks : List TokT) (S' : List UB) : Bool :=
  let r := toks.foldl (stepT cfg) ⟨S, true⟩
  r.ok && stkEq r.stack S'

theorem segOkT_spec {cfg : CfgT} {S S' : List UB} {toks : List TokT}
    (h : segOkT cfg S toks S' = true) : toks.foldl (stepT cfg) ⟨S, true⟩ = ⟨S', true⟩ := by
  simp only [segOkT, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e := stkEq_eq h2
  cases hr : toks.foldl (stepT cfg) ⟨S, true⟩ with
  | mk s o =>
    rw [hr] at h1 e
    simp only at h1 e
    rw [h1, e]

theorem segOkT_of_spec {cfg : CfgT} {S S' : List UB} {toks : List TokT}
    (h : toks.foldl (stepT cfg) ⟨S, true⟩ = ⟨S', true⟩) : segOkT cfg S toks S' = true := by
  have hs : ∀ s : List UB, stkEq s s = true := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih =>
      simp only [stkEq, ih, Bool.and_true]
      simp [ubEq]
  simp only [segOkT, h, Bool.true_and]
  exact hs S'

/-- 区切りをつなぐ。 -/
theorem segOkT_append {cfg : CfgT} {A B C : List UB} {t₁ t₂ : List TokT}
    (h₁ : segOkT cfg A t₁ B = true) (h₂ : segOkT cfg B t₂ C = true) :
    segOkT cfg A (t₁ ++ t₂) C = true := by
  apply segOkT_of_spec
  rw [List.foldl_append, segOkT_spec h₁, segOkT_spec h₂]

/-- 根の山から空の山までの区切りの検査は、木の検査。 -/
theorem runOkT_of_segOkT {cfg : CfgT} {toks : List TokT}
    (h : segOkT cfg [root cfg.base.den] toks [] = true) : runOkT cfg toks = true := by
  simp only [runOkT, segOkT_spec h]
  rfl

/-! ## 小さな試験 -/

/-- 試験の箱：`q = (8, [−1,1], [−1,1], [−1,1])`（単位元の近く、`R i i ≥ (64 − 3)/67`、`|R i j| ≤ 18/64`）。 -/
def testB : Fin 4 → Iv := fun a => if a = 0 then ⟨8, 8⟩ else ⟨-1, 1⟩

-- 行 [0,0,4,3]（4 R₂₂ > 3）は軸 2 で受理：N R₂₂ ≥ 61、N ≤ 67、4·61 − 3·67 = 43 > 0。
example : linsOkT testB 2 [[0, 0, 4, 3]] = true := by decide +kernel

-- 同じ行は軸 0（4 R₀₂ > 3）では受理されない。
example : linsOkT testB 0 [[0, 0, 4, 3]] = false := by decide +kernel

-- 帯の形 −19/50 < R₀₂ < 19/50 の 2 行は軸 0 で受理：|N R₀₂| ≤ 18、N ≥ 61、19·61 − 50·18 = 259 > 0。
example : linsOkT testB 0 [[0, 0, 50, -19], [0, 0, -50, -19]] = true := by decide +kernel

-- 帯を 1/5 に狭めると受理されない：61 − 5·18 < 0。
example : linsOkT testB 0 [[0, 0, 5, -1], [0, 0, -5, -1]] = false := by decide +kernel

-- 2 行のうち 1 行だけ成り立つ並びは受理されない。
example : linsOkT testB 0 [[0, 0, 50, -19], [0, 0, 4, 3]] = false := by decide +kernel

-- 空の並び（番号の書き違い）は受理されない。
example : linsOkT testB 2 [] = false := by decide +kernel

example : leafOkT ⟨⟨8, 1, 0, 0, [], []⟩, [[[0, 0, 4, 3]]]⟩ ⟨-1, 1, -1, 1, -1, 1⟩ (.T 2 1) = false := by
  decide +kernel

example : leafOkT ⟨⟨8, 1, 0, 0, [], []⟩, [[[0, 0, 4, 3]]]⟩ ⟨-1, 1, -1, 1, -1, 1⟩ (.T 2 0) = true := by
  decide +kernel

end PackLean.NS5L.Core
