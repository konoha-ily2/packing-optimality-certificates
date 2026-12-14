import PackLean.NS5L.Tree

/-!
# NS5L 段 2：箱の木の歩みを区切って確かめる（2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。大きな木（pr12l3・pr8l2）の `runOk` を 1 本の `decide +kernel` に
せず、字句の並びを区切り `t₀ ++ t₁ ++ …` に分け、区切りごとに「山 `Sₖ` から歩いて全部受理、山が `Sₖ₊₁`」
（`segOk`）を別々に確かめる。`Tree.lean` は直さない（直すと pr5 の木も作り直しになる）。

* `segOk cfg S toks S'`：山 `S` から `toks` を歩いて、全部受理かつ山が `S'`（箱の比べは `ubEq`）。
* `segOk_append`：区切りをつなぐ。`runOk_of_segOk`：根の山 `[root den]` から空の山まで。
-/

namespace PackLean.NS5L.Core

/-- 箱の 6 つの端を比べる。 -/
def ubEq (a b : UB) : Bool :=
  a.l0 == b.l0 && a.h0 == b.h0 && a.l1 == b.l1 && a.h1 == b.h1 && a.l2 == b.l2 && a.h2 == b.h2

theorem ubEq_eq {a b : UB} (h : ubEq a b = true) : a = b := by
  cases a; cases b
  simp only [ubEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  subst h1 h2 h3 h4 h5 h6
  rfl

/-- 山（箱の並び）を比べる。 -/
def stkEq : List UB → List UB → Bool
  | [], [] => true
  | a :: s, b :: t => ubEq a b && stkEq s t
  | _, _ => false

theorem stkEq_eq : ∀ {s t : List UB}, stkEq s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    simp only [stkEq, Bool.and_eq_true] at h
    rw [ubEq_eq h.1, stkEq_eq h.2]
  | [], _ :: _, h => by simp [stkEq] at h
  | _ :: _, [], h => by simp [stkEq] at h

/-- 1 歩の受理は、始めの `ok` に `&&` で掛かるだけ。 -/
theorem step_ok (cfg : Cfg) (st : List UB) (b : Bool) (t : Tok) :
    step cfg ⟨st, b⟩ t = ⟨(step cfg ⟨st, true⟩ t).stack, b && (step cfg ⟨st, true⟩ t).ok⟩ := by
  cases st with
  | nil => simp [step]
  | cons x rest =>
    cases t <;> simp [step]

theorem foldl_ok (cfg : Cfg) (toks : List Tok) : ∀ (st : List UB) (b : Bool),
    toks.foldl (step cfg) ⟨st, b⟩ =
      ⟨(toks.foldl (step cfg) ⟨st, true⟩).stack, b && (toks.foldl (step cfg) ⟨st, true⟩).ok⟩ := by
  induction toks with
  | nil => intro st b; simp
  | cons t ts ih =>
    intro st b
    simp only [List.foldl_cons]
    rw [step_ok cfg st b t, ih, ih (step cfg ⟨st, true⟩ t).stack (step cfg ⟨st, true⟩ t).ok]
    simp [Bool.and_assoc]

/-- 区切りの検査：山 `S` から `toks` を歩いて全部受理、山が `S'`。 -/
def segOk (cfg : Cfg) (S : List UB) (toks : List Tok) (S' : List UB) : Bool :=
  let r := toks.foldl (step cfg) ⟨S, true⟩
  r.ok && stkEq r.stack S'

theorem segOk_spec {cfg : Cfg} {S S' : List UB} {toks : List Tok} (h : segOk cfg S toks S' = true) :
    toks.foldl (step cfg) ⟨S, true⟩ = ⟨S', true⟩ := by
  simp only [segOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e := stkEq_eq h2
  cases hr : toks.foldl (step cfg) ⟨S, true⟩ with
  | mk s o =>
    rw [hr] at h1 e
    simp only at h1 e
    rw [h1, e]

theorem segOk_of_spec {cfg : Cfg} {S S' : List UB} {toks : List Tok}
    (h : toks.foldl (step cfg) ⟨S, true⟩ = ⟨S', true⟩) : segOk cfg S toks S' = true := by
  have hs : ∀ s : List UB, stkEq s s = true := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih =>
      simp only [stkEq, ih, Bool.and_true]
      simp [ubEq]
  simp only [segOk, h, Bool.true_and]
  exact hs S'

/-- 区切りをつなぐ。 -/
theorem segOk_append {cfg : Cfg} {A B C : List UB} {t₁ t₂ : List Tok}
    (h₁ : segOk cfg A t₁ B = true) (h₂ : segOk cfg B t₂ C = true) :
    segOk cfg A (t₁ ++ t₂) C = true := by
  apply segOk_of_spec
  rw [List.foldl_append, segOk_spec h₁, segOk_spec h₂]

/-- 根の山から空の山までの区切りの検査は、木の検査。 -/
theorem runOk_of_segOk {cfg : Cfg} {toks : List Tok} (h : segOk cfg [root cfg.den] toks [] = true) :
    runOk cfg toks = true := by
  simp only [runOk, segOk_spec h]
  rfl

end PackLean.NS5L.Core
