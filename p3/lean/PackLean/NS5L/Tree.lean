import PackLean.NS5L.Core

/-!
# NS5L 段 1：箱の木の歩み（チャート 0、整数だけ、2026-12-02）

設計 `plan/NS5L_design.md` 3 節 案 B・11 節。Mathlib は使わない（`decide +kernel` で評価する）。
意味づけ（健全性）は `NS5L/TreeSound.lean`。

回転はチャート 0 の四元数 `q = (den, u₀, u₁, u₂)`、`u` の箱 `UB`（3 軸の整数の端）。
字句（前順）：

* `S a`：箱を軸 `a` の中点（`(l + h) / 2`）で 2 つに割る（低い側を先に）。
* `D m`：立方体の回転 `P_m`（`cfg.syms` の `m` 番、行ごとの 9 個の整数）で、箱の上で
  `N·(tr(P_m R) − tr R) > 0`（`quadLo`）。最大のトレースの代表は来ない。
* `F e ix`：回転の成分の区間 `e`（`lo, hi` を行ごとに 18 個、分母 `D`）を `entryOk` で確かめ、
  点の番号 `ix`（軸ごとに `vp, vm` の 6 個、`cfg.pts` の番号）で面 0 の検査 `faceOk`。
-/

namespace PackLean.NS5L.Core

/-- `u` の箱（チャート 0）。 -/
structure UB where
  l0 : Int
  h0 : Int
  l1 : Int
  h1 : Int
  l2 : Int
  h2 : Int
deriving Repr

/-- 箱の四元数の 4 成分の区間（成分 0 は `den` ちょうど）。 -/
def qBox (den : Int) (b : UB) : Fin 4 → Iv := fun a =>
  match a.val with
  | 0 => ⟨den, den⟩
  | 1 => ⟨b.l0, b.h0⟩
  | 2 => ⟨b.l1, b.h1⟩
  | _ => ⟨b.l2, b.h2⟩

/-- 軸 `a` の低い側の半分。 -/
def UB.lower (b : UB) : Nat → UB
  | 0 => { b with h0 := (b.l0 + b.h0) / 2 }
  | 1 => { b with h1 := (b.l1 + b.h1) / 2 }
  | _ => { b with h2 := (b.l2 + b.h2) / 2 }

/-- 軸 `a` の高い側の半分。 -/
def UB.upper (b : UB) : Nat → UB
  | 0 => { b with l0 := (b.l0 + b.h0) / 2 }
  | 1 => { b with l1 := (b.l1 + b.h1) / 2 }
  | _ => { b with l2 := (b.l2 + b.h2) / 2 }

/-- 字句。 -/
inductive Tok where
  | S (a : Nat)
  | D (m : Nat)
  | F (e : List Int) (ix : List Nat)
deriving Repr

/-- 件ごとの定数：`u` の分母 `den`、成分の分母 `D`、`c = D s0/2`、面の高さ `h`（`h ≤ D ρ`）、
駒の点（分母 `D` の 3 個の整数）、立方体の回転（9 個の整数）。 -/
structure Cfg where
  den : Int
  D : Int
  c : Int
  h : Int
  pts : List (List Int)
  syms : List (List Int)

/-- 点の番号 `k` の座標（番号が範囲の外なら原点）。 -/
def ptOf (pts : List (List Int)) (k : Nat) : Fin 3 → Int := fun j => (pts.getD k []).getD j.val 0

/-- 18 個の整数から成分の区間。 -/
def ivOf (e : List Int) : Fin 3 → Fin 3 → Iv := fun i j =>
  ⟨e.getD (2 * (3 * i.val + j.val)) 0, e.getD (2 * (3 * i.val + j.val) + 1) 0⟩

/-- 9 成分とも `entryOk`。 -/
def entriesOk (B : Fin 4 → Iv) (D : Int) (R : Fin 3 → Fin 3 → Iv) : Bool :=
  entryOk B D (R 0 0).lo (R 0 0).hi 0 0 && entryOk B D (R 0 1).lo (R 0 1).hi 0 1 &&
  entryOk B D (R 0 2).lo (R 0 2).hi 0 2 && entryOk B D (R 1 0).lo (R 1 0).hi 1 0 &&
  entryOk B D (R 1 1).lo (R 1 1).hi 1 1 && entryOk B D (R 1 2).lo (R 1 2).hi 1 2 &&
  entryOk B D (R 2 0).lo (R 2 0).hi 2 0 && entryOk B D (R 2 1).lo (R 2 1).hi 2 1 &&
  entryOk B D (R 2 2).lo (R 2 2).hi 2 2

/-- `N·(tr(P R) − tr R)` の項の並び（`tr(P R) = Σᵢⱼ P i j · R j i`）。 -/
def symTerms (P : List Int) : List (Int × Fin 4 × Fin 4) :=
  sc (P.getD 0 0) (rqTerms 0 0) ++ sc (P.getD 1 0) (rqTerms 1 0) ++ sc (P.getD 2 0) (rqTerms 2 0) ++
  sc (P.getD 3 0) (rqTerms 0 1) ++ sc (P.getD 4 0) (rqTerms 1 1) ++ sc (P.getD 5 0) (rqTerms 2 1) ++
  sc (P.getD 6 0) (rqTerms 0 2) ++ sc (P.getD 7 0) (rqTerms 1 2) ++ sc (P.getD 8 0) (rqTerms 2 2) ++
  (sc (-1) (rqTerms 0 0) ++ sc (-1) (rqTerms 1 1) ++ sc (-1) (rqTerms 2 2))

/-- 単位行列（`syms` の番号が範囲の外のときの値。`D` の葉は受理されない）。 -/
def idL : List Int := [1, 0, 0, 0, 1, 0, 0, 0, 1]

/-- 葉の検査（`S` は葉でない）。 -/
def leafOk (cfg : Cfg) (b : UB) : Tok → Bool
  | .S _ => false
  | .D m => decide (0 < quadLo (qBox cfg.den b) (symTerms (cfg.syms.getD m idL)))
  | .F e ix =>
      entriesOk (qBox cfg.den b) cfg.D (ivOf e) &&
        faceOk cfg.c cfg.h cfg.D (ivOf e)
          (fun i => ptOf cfg.pts (ix.getD (2 * i.val) 0))
          (fun i => ptOf cfg.pts (ix.getD (2 * i.val + 1) 0))

/-- 歩みの状態：箱の山と、ここまで受理されたか。 -/
structure St where
  stack : List UB
  ok : Bool

/-- 1 歩。 -/
def step (cfg : Cfg) (s : St) (t : Tok) : St :=
  match s.stack with
  | [] => ⟨[], false⟩
  | b :: rest =>
      match t with
      | .S a => ⟨b.lower a :: b.upper a :: rest, s.ok⟩
      | t => ⟨rest, s.ok && leafOk cfg b t⟩

/-- 9 個の整数 `P`（行ごと）が立方体の回転：`Pᵀ P = 1`・行列式 1・行ごとに `Σⱼ |P i j| ≤ 1`（`natAbs` で）。 -/
def symOk (P : List Int) : Bool :=
  let p := fun k => P.getD k 0
  decide (p 0 * p 0 + p 3 * p 3 + p 6 * p 6 = 1) && decide (p 0 * p 1 + p 3 * p 4 + p 6 * p 7 = 0) &&
  decide (p 0 * p 2 + p 3 * p 5 + p 6 * p 8 = 0) && decide (p 1 * p 0 + p 4 * p 3 + p 7 * p 6 = 0) &&
  decide (p 1 * p 1 + p 4 * p 4 + p 7 * p 7 = 1) && decide (p 1 * p 2 + p 4 * p 5 + p 7 * p 8 = 0) &&
  decide (p 2 * p 0 + p 5 * p 3 + p 8 * p 6 = 0) && decide (p 2 * p 1 + p 5 * p 4 + p 8 * p 7 = 0) &&
  decide (p 2 * p 2 + p 5 * p 5 + p 8 * p 8 = 1) &&
  decide (p 0 * (p 4 * p 8 - p 5 * p 7) - p 1 * (p 3 * p 8 - p 5 * p 6) + p 2 * (p 3 * p 7 - p 4 * p 6) = 1) &&
  decide ((p 0).natAbs + (p 1).natAbs + (p 2).natAbs ≤ 1) &&
  decide ((p 3).natAbs + (p 4).natAbs + (p 5).natAbs ≤ 1) &&
  decide ((p 6).natAbs + (p 7).natAbs + (p 8).natAbs ≤ 1)

/-- 根の箱 `[-den, den]³`。 -/
def root (den : Int) : UB := ⟨-den, den, -den, den, -den, den⟩

/-- **木の検査**：根から字句の並びを歩いて、全部受理され、山が空になる。 -/
def runOk (cfg : Cfg) (toks : List Tok) : Bool :=
  let s := toks.foldl (step cfg) ⟨[root cfg.den], true⟩
  s.ok && s.stack.isEmpty

end PackLean.NS5L.Core
