import PackLean.D28.Core

/-! A Mathlib-free copy of `RD2.MixFast.Pack2.mixOk`, the test of a mixed leaf (rule Ca); RD2c stage 4, 2026-12-02.

The segment modules import only `D28.Core`, which is light (about 3 s). Importing `RD2.MixFast` brings in Mathlib
and takes about 21 s per module (measured on 2026-12-02), so the definitions of the test are copied literally.
That the copy returns the same value as the original (`mixOk_eq`) is proved in `Formal/TetFarKM.lean`. Three places differ:
`List.zipWith3` (Mathlib) → `zw3`, `Nat.ofDigits` (Mathlib) → `ofDigitsC`, and the sum over `Finset.range` in
`slotOk` → the sum over `List.range` (`|a|` is `natAbs`). -/

namespace PackLean.D28.MixCore

open PackLean.D28

def zw3 (f : Int → Int → Int → Int) : List Int → List Int → List Int → List Int
  | x :: xs, y :: ys, z :: zs => f x y z :: zw3 f xs ys zs
  | _, _, _ => []

def ofDigitsC (b : Nat) : List Nat → Nat
  | [] => 0
  | h :: t => h + b * ofDigitsC b t

/-! ## `TetMix.slotOk`, `TetMixBox.bI` -/

def slotOk (m qa nv : Nat) (as : List (Nat × List Int)) : Bool :=
  as.all (fun t => decide (t.1 < nv)) &&
  decide ((as.map fun t => t.2.getD 0 0).sum = (qa : Int)) &&
  (List.range m).all (fun k => decide ((as.map fun t => t.2.getD (k + 1) 0).sum = 0)) &&
  as.all (fun t => decide (((List.range m).map fun k => ((t.2.getD (k + 1) 0).natAbs : Int)).sum ≤ t.2.getD 0 0))

def bI (f i : Nat) : Int := nth (nth [[-1, -1, -1], [-1, 1, 1], [1, -1, 1], [1, 1, -1]] f []) i 0

/-! ## `MixFast` (parts of the dense version) -/

def qlin (a b c : Int) (q1 q2 q3 : Quad) : Quad := zw3 (fun x y z => a * x + b * y + c * z) q1 q2 q3

def cmon : List (List Nat) :=
  [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [2, 0, 0], [1, 1, 0], [1, 0, 1], [0, 2, 0], [0, 1, 1],
   [0, 0, 2], [3, 0, 0], [2, 1, 0], [2, 0, 1], [1, 2, 0], [1, 1, 1], [1, 0, 2], [0, 3, 0], [0, 2, 1],
   [0, 1, 2], [0, 0, 3]]

section Prob

variable (P : Prob) (nb : NBox) (rb : RBox)

def rq (i j : Nat) : Quad := nth (rotQ (rboxQ P.rden rb)).1 (3 * i + j) []

def cx : Int := (nb.l0 + nb.h0) / 2
def wx : Int := (nb.h0 - nb.l0) / 2
def cy : Int := (nb.l1 + nb.h1) / 2
def wy : Int := (nb.h1 - nb.l1) / 2

def LL : Int := (P.c0.den : Int) * P.beta.den * nb.kden

def Mn (j : Nat) : Quad × Quad × Quad :=
  let l := 4 * LL P nb
  (qlin (l * cx nb) (l * cy nb) (l * P.nden) (rq P rb 0 j) (rq P rb 1 j) (rq P rb 2 j),
   qsmul (l * wx nb) (rq P rb 0 j), qsmul (l * wy nb) (rq P rb 1 j))

def Mf (f j : Nat) : Quad × Quad × Quad :=
  let l := LL P nb
  let B := qlin (bI f 0) (bI f 1) (bI f 2) (rq P rb 0 j) (rq P rb 1 j) (rq P rb 2 j)
  let d := (bI 2 0 - bI f 0) * cx nb + (bI 2 1 - bI f 1) * cy nb + (bI 2 2 - bI f 2) * P.nden
  (qsmul (l * d) B, qsmul (l * ((bI 2 0 - bI f 0) * wx nb)) B, qsmul (l * ((bI 2 1 - bI f 1) * wy nb)) B)

def Wj (sl : List (Nat × List Int)) (j : Nat) : List FE :=
  (List.range 6).map fun k => sl.foldl (fun acc t =>
    fadd acc (fsmul (t.2.getD k 0) (vecGet (nth P.verts t.1 []) j P.nb))) (fzero P.nb)

def pairs (sl : List (List (Nat × List Int))) : List (List FE × (Quad × Quad × Quad)) :=
  (List.range 3).map (fun j => (Wj P (nth sl 0 []) j, Mn P nb rb j)) ++
  (List.range 3).map (fun j => (Wj P (nth sl 1 []) j, Mf P nb rb 0 j)) ++
  (List.range 3).map (fun j => (Wj P (nth sl 2 []) j, Mf P nb rb 1 j)) ++
  (List.range 3).map (fun j => (Wj P (nth sl 3 []) j, Mf P nb rb 3 j))

def G (e : Nat) : FE :=
  let bk : Int := (P.beta.den : Int) * nb.kden
  let ck : Int := (P.c0.den : Int) * nb.kden
  match e with
  | 0 => fadd (fadd (fsmul (bk * (cx nb - cy nb + P.nden)) P.c0.num)
      (fofInt P.nb ((P.c0.den : Int) * P.beta.den * nb.knum * P.nden))) (fsmul (ck * cy nb) P.beta.num)
  | 1 => fsmul (bk * wx nb) P.c0.num
  | _ => fadd (fsmul (-(bk * wy nb)) P.c0.num) (fsmul (ck * wy nb) P.beta.num)

def Nq (qa : Nat) : Quad := qsmul (-(4 * (qa : Int) * P.dv)) (rotQ (rboxQ P.rden rb)).2

end Prob

/-! ## `MixFast.Pack` (packing) -/

def pw (n : Nat) : Int := ((2 ^ n : Nat) : Int)

def cidx : List Nat := [0, 1, 4, 16, 2, 5, 17, 8, 20, 32, 3, 6, 18, 9, 21, 33, 12, 24, 36, 48]
def qidx : List Nat := [0, 1, 4, 16, 2, 5, 17, 8, 20, 32]

def digit (B Y p : Nat) : Int := (((Y >>> p) % 2 ^ B : Nat) : Int) - ((2 ^ (B - 1) : Nat) : Int)

/-! ## `MixFast.Pack2` -/

def packQ (B : Nat) (q : Quad) : Int := (List.zip q qidx).foldl (fun acc t => acc + t.1 * pw (B * t.2)) 0

def bias (B : Nat) : Nat := ofDigitsC (2 ^ B) (List.replicate 49 (2 ^ (B - 1)))

def blkP (B : Nat) (e : List Nat) (cnt : Nat) (Xs : List Int) : Poly :=
  let Ys := Xs.map fun X => (X + (bias B : Int)).toNat
  List.zip ((cmon.take cnt).map fun m => e ++ m) ((cidx.take cnt).map fun r => Ys.map fun Y => digit B Y (r * B))

def ac (a : List Int) (w : FE) (q : Int) : List Int := List.zipWith (fun x c => x + c * q) a w

def addPair (acc : List (List Int)) (p : List FE × (Int × Int × Int)) : List (List Int) :=
  match p.1, acc with
  | [w0, w1, w2, w3, w4, w5], [a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32, a40, a41, a42, a50, a51, a52] =>
    let q1 := p.2.1; let qx := p.2.2.1; let qy := p.2.2.2
    [ac a00 w0 q1, ac a01 w0 qx, ac a02 w0 qy, ac a10 w1 q1, ac a11 w1 qx, ac a12 w1 qy, ac a20 w2 q1, ac a21 w2 qx, ac a22 w2 qy, ac a30 w3 q1, ac a31 w3 qx, ac a32 w3 qy, ac a40 w4 q1, ac a41 w4 qx, ac a42 w4 qy, ac a50 w5 q1, ac a51 w5 qx, ac a52 w5 qy]
  | _, _ => acc

def cub (B : Nat) (a b c d : List Int) : List Int :=
  List.zipWith (· + ·) (List.zipWith (fun x y => x + y * pw B) a b)
    (List.zipWith (fun x y => x * pw (4 * B) + y * pw (16 * B)) c d)

def iadd (a b : List Int) : List Int := List.zipWith (· + ·) a b

def amax (l : List Int) : Nat := l.foldl (fun a z => max a z.natAbs) 0

def pM (B : Nat) (m : Quad × Quad × Quad) : Int × Int × Int := (packQ B m.1, packQ B m.2.1, packQ B m.2.2)

def nW (prs : List (List FE × (Quad × Quad × Quad))) : Nat :=
  prs.foldl (fun a p => max a (p.1.foldl (fun b f => max b (amax f)) 0)) 0
def nM (prs : List (List FE × (Quad × Quad × Quad))) : Nat :=
  prs.foldl (fun a p => max a (max (amax p.2.1) (max (amax p.2.2.1) (amax p.2.2.2)))) 0

section Prob2

variable (B : Nat) (P : Prob) (nb : NBox) (rb : RBox)

def pairs2 (sl : List (List (Nat × List Int))) : List (List FE × (Int × Int × Int)) :=
  (pairs P nb rb sl).map fun p => (p.1, pM B p.2)

def bndOk (qa : Nat) (sl : List (List (Nat × List Int))) : Bool :=
  let prs := pairs P nb rb sl
  decide (8 * ((max (amax (G P nb 0)) (max (amax (G P nb 1)) (amax (G P nb 2)))) * amax (Nq P rb qa)
    + prs.length * (nW prs * nM prs)) < 2 ^ (B - 1))

def allT (qa : Nat) (sl : List (List (Nat × List Int))) : List (List Int) :=
  let n := packQ B (Nq P rb qa)
  let z := List.replicate P.nb (0 : Int)
  (pairs2 B P nb rb sl).foldl addPair
    ([(G P nb 0).map (· * n), (G P nb 1).map (· * n), (G P nb 2).map (· * n)] ++ List.replicate 15 z)

def fastPoly (qa : Nat) (sl : List (List (Nat × List Int))) : Poly :=
  match allT B P nb rb qa sl with
  | [t00, t01, t02, t10, t11, t12, t20, t21, t22, t30, t31, t32, t40, t41, t42, t50, t51, t52] =>
    blkP B [0, 0] 20 (cub B t00 t30 t40 t50) ++
    blkP B [1, 0] 20 (cub B (iadd t01 t10) t31 t41 t51) ++
    blkP B [0, 1] 20 (cub B (iadd t02 t20) t32 t42 t52) ++
    blkP B [2, 0] 10 t11 ++ blkP B [1, 1] 10 (iadd t12 t21) ++ blkP B [0, 2] 10 t22
  | _ => []

def mixLb (qa : Nat) (sl : List (List (Nat × List Int))) : Int :=
  (fastPoly B P nb rb qa sl).foldl (fun acc (e : Mono × FE) =>
    acc + monoLb (if e.1.all (· == 0) then 0 else if e.1.all (· % 2 == 0) then 1 else 2)
      (loHi P.sqb e.2)) 0

def mixOk (qa : Nat) (sl : List (List (Nat × List Int))) : Bool :=
  decide (0 < qa) && slotOk 5 qa P.verts.length (nth sl 0 []) &&
  slotOk 5 qa P.verts.length (nth sl 1 []) && slotOk 5 qa P.verts.length (nth sl 2 []) &&
  slotOk 5 qa P.verts.length (nth sl 3 []) && decide (0 < P.verts.length) &&
  bndOk B P nb rb qa sl && decide (0 ≤ mixLb B P nb rb qa sl)

end Prob2

end PackLean.D28.MixCore
