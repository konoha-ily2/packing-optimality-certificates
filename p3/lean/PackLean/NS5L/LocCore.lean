import PackLean.NS5L.IvPoly

/-!
# NS5L 段 5：近傍の箱の木（4 変数の箱、整数だけ、Mathlib なし、2026-12-05）

設計 `plan/NS5L_design.md` 18.3 節の部品 4（`LocCore`）。pr3l3 の R* の近傍 `q = q*⊗(1, u)`、`u = ρθ` を
4 変数 `(ρ, θ₀, θ₁, θ₂)` の箱で覆う（領域 6 つ＝`θ` の 1 成分が ±1 の面は、その成分の幅 0 の根の箱）。
箱の端は分母 `D` の整数。意味づけは `NS5L/LocSound.lean`。

* 字句 `S a`（軸 `a` を中点で割る、低い側を先に）・`W k`（幅の式 `k` の下限 > 0）・`F`（面の式：
  符号の式がどれも決まった符号、かつ面の値の式のどれかの上限 < 0）。
* 葉の式は `IvPoly.polyIv`（係数は分母 `C` の区間、次数の上限 `dm` つき）。
-/

namespace PackLean.NS5L.Core

/-- 近傍の木の字句。 -/
inductive LTok where
  | S (a : Nat)
  | W (k : Nat)
  | F
deriving Repr

/-- 近傍の木の定数：箱の分母 `D`、幅の式（次数の上限と項）、符号の式（正か、次数の上限、項）、面の値の式。 -/
structure LocCfg where
  D : Int
  ws : List (Nat × List (List Nat × Iv))
  as : List (Bool × Nat × List (List Nat × Iv))
  gs : List (Nat × List (List Nat × Iv))

/-- 端の並びから区間の並び。 -/
def boxOf (lo hi : List Int) : List Iv := List.zipWith Iv.mk lo hi

/-- 式 1 本の区間。 -/
def evalL (B : List Iv) (D : Int) (p : Nat × List (List Nat × Iv)) : Iv := polyIv B D p.1 p.2

/-- 符号の式 1 本の検査。 -/
def signOk (B : List Iv) (D : Int) (a : Bool × Nat × List (List Nat × Iv)) : Bool :=
  degOk B a.2.1 a.2.2 &&
    (if a.1 then decide (0 < (polyIv B D a.2.1 a.2.2).lo) else decide ((polyIv B D a.2.1 a.2.2).hi < 0))

/-- 面の値の式 1 本の検査。 -/
def gOk (B : List Iv) (D : Int) (g : Nat × List (List Nat × Iv)) : Bool :=
  degOk B g.1 g.2 && decide ((evalL B D g).hi < 0)

/-- 葉の検査。 -/
def leafOkL (c : LocCfg) (lo hi : List Int) : LTok → Bool
  | .S _ => false
  | .W k =>
    let p := c.ws.getD k (0, [])
    degOk (boxOf lo hi) p.1 p.2 && decide (0 < (evalL (boxOf lo hi) c.D p).lo)
  | .F => c.as.all (signOk (boxOf lo hi) c.D) && c.gs.any (gOk (boxOf lo hi) c.D)

/-- 歩みの状態。 -/
structure LSt where
  stack : List (List Int × List Int)
  ok : Bool

/-- 1 歩。 -/
def stepL (c : LocCfg) (s : LSt) (t : LTok) : LSt :=
  match s.stack with
  | [] => ⟨[], false⟩
  | b :: rest =>
    match t with
    | .S a =>
      let m := (b.1.getD a 0 + b.2.getD a 0) / 2
      ⟨(b.1, b.2.set a m) :: (b.1.set a m, b.2) :: rest, s.ok⟩
    | t => ⟨rest, s.ok && leafOkL c b.1 b.2 t⟩

/-- 木の検査：根の箱の並び `roots` から歩み、最後まで受理して箱が残らない。 -/
def runOkL (c : LocCfg) (roots : List (List Int × List Int)) (toks : List LTok) : Bool :=
  let s := toks.foldl (stepL c) ⟨roots, true⟩
  s.ok && s.stack.isEmpty

/-- 近傍の式のデータ（`u` の指数と、`(x, y, z, s, r)` の整数係数の多項式）と葉の項（`(ρ, θ)` の指数と係数の
区間）の対応の検査。`dv`（`ρ` で割る形）なら `ρ` の指数は `|α| − 1`（`|α| ≥ 1`）、そうでなければ `|α|`。 -/
def relOk (B5 : List Iv) (D5 C : Int) (dv : Bool) :
    List (List Nat × List (List Nat × Int)) → List (List Nat × Iv) → Bool
  | [], [] => true
  | t :: ts, l :: ls =>
    (l.1 == ((if dv then t.1.sum - 1 else t.1.sum) :: t.1)) && (t.1.length == 3) &&
      (!dv || decide (1 ≤ t.1.sum)) && coefOk B5 D5 C t.2 l.2 && relOk B5 D5 C dv ts ls
  | _, _ => false

/-- 平らな整数の並び `[e₀, …, e₄, k, …]` から 5 変数の整数係数の多項式へ（精緻化を軽くするための形）。 -/
def chunk6 : List Int → List (List Nat × Int)
  | e0 :: e1 :: e2 :: e3 :: e4 :: k :: t =>
    ([e0.toNat, e1.toNat, e2.toNat, e3.toNat, e4.toNat], k) :: chunk6 t
  | _ => []

/-- 1 行 `[a₀, a₁, a₂, 係数の多項式の平らな並び…]` を `(α, 係数の多項式)` へ。 -/
def decRow : List Int → List Nat × List (List Nat × Int)
  | a0 :: a1 :: a2 :: t => ([a0.toNat, a1.toNat, a2.toNat], chunk6 t)
  | _ => ([], [])

/-- 近傍の式のデータを平らな行の並びから。 -/
def decU (l : List (List Int)) : List (List Nat × List (List Nat × Int)) := l.map decRow

end PackLean.NS5L.Core
