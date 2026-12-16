import PackLean.RD2.TetMixBox

/-!
# RD2h (2026-11-29): a fast version of the mixed lower bound (dense coefficients)

Written by hand (Claude, Opus 5.5). Design: `plan/RD2_leaf_rules.md` §17.4 (a), §18.

`TetMixBox.mixPoly` builds the polynomial with the sparse `padd`/`pmul` (sorting and merging
monomials). Here the same polynomial is built directly as its dense coefficients:

* the polynomial is `Σ_{pairs} W · M + const`, one pair per (slot, coordinate `j` of the vertex):
  `W = Σ_t v_{t,j} · (a_t)` is a linear form in `x` with coefficients in the field (6 entries,
  `1, x₀, x₁, s₁, s₂, s₃`), `M` is an integer polynomial `Q₁ + x₀ Q_{x₀} + x₁ Q_{x₁}` (three
  integer quadratics in `s`) collecting the `n`-part and the rotation `Rq_{ij}`;
* `T k e = Σ_pairs W_k · M_e` (18 field-valued quadratics): only `fsmul` (integer times field
  element), no field product (`fmul`) and no sorting;
* the grid: three cubics in `s` (for `1, x₀, x₁`) and three quadratics (for `x₀², x₀x₁, x₁²`),
  90 coefficients, assembled from the `T k e` by re-indexing (`cubS`).

`mixLbFast` applies the rule of `mixLb` to this grid.
-/

namespace PackLean.RD2.MixFast

open PackLean.D28 (FE fadd fsmul fofInt fzero Mono Poly loHi monoLb Prob NBox RBox rboxQ rotQ Quad
  nth vecGet qsmul)
open PackLean.RD2.TetMixBox (bI)
open PackLean.RD2.TetMix (slotOk)

/-- Componentwise sum of vectors of field elements. -/
def vadd (a b : List FE) : List FE := List.zipWith fadd a b

/-- `c · Q`: an integer quadratic times a field element. -/
def qF (c : FE) (q : Quad) : List FE := q.map fun r => fsmul r c

/-- `a Q₁ + b Q₂ + c Q₃` for integer quadratics. -/
def qlin (a b c : ℤ) (q1 q2 q3 : Quad) : Quad := List.zipWith3 (fun x y z => a * x + b * y + c * z) q1 q2 q3

/-- The cubic `C + s₁ U₁ + s₂ U₂ + s₃ U₃` (all four field-valued quadratics, in the order of
`TetMixBox.qmon`), in the order of `cmon`. -/
def cubS : List FE → List FE → List FE → List FE → List FE
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9],
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9], [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9] =>
    [c0, fadd c1 a0, fadd c2 b0, fadd c3 d0, fadd c4 a1, fadd c5 (fadd a2 b1), fadd c6 (fadd a3 d1),
     fadd c7 b2, fadd c8 (fadd b3 d2), fadd c9 d3,
     a4, fadd a5 b4, fadd a6 d4, fadd a7 b5, fadd a8 (fadd b6 d5), fadd a9 d6,
     b7, fadd b8 d7, fadd b9 d8, d9]
  | _, _, _, _ => []

/-- The 20 monomials of degree `≤ 3` in `(s₁, s₂, s₃)` (the first 10 are those of `qmon`). -/
def cmon : List (List ℕ) :=
  [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [2, 0, 0], [1, 1, 0], [1, 0, 1], [0, 2, 0], [0, 1, 1],
   [0, 0, 2], [3, 0, 0], [2, 1, 0], [2, 0, 1], [1, 2, 0], [1, 1, 1], [1, 0, 2], [0, 3, 0], [0, 2, 1],
   [0, 1, 2], [0, 0, 3]]

/-- A block of the grid as a sparse polynomial: the `n` part `e` times the monomials `cmon`. -/
def blk (e : List ℕ) (c : List FE) : Poly := List.zip (cmon.map fun m => e ++ m) c

/-- One pair added to all eighteen `T k e` (in the order `3 k + e`). -/
def addPair (acc : List (List FE)) (p : List FE × (Quad × Quad × Quad)) : List (List FE) :=
  match p.1, acc with
  | [w0, w1, w2, w3, w4, w5], [a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32, a40, a41, a42, a50, a51, a52] =>
    let q1 := p.2.1; let qx := p.2.2.1; let qy := p.2.2.2
    [vadd a00 (qF w0 q1), vadd a01 (qF w0 qx), vadd a02 (qF w0 qy), vadd a10 (qF w1 q1), vadd a11 (qF w1 qx), vadd a12 (qF w1 qy), vadd a20 (qF w2 q1), vadd a21 (qF w2 qx), vadd a22 (qF w2 qy), vadd a30 (qF w3 q1), vadd a31 (qF w3 qx), vadd a32 (qF w3 qy), vadd a40 (qF w4 q1), vadd a41 (qF w4 qx), vadd a42 (qF w4 qy), vadd a50 (qF w5 q1), vadd a51 (qF w5 qx), vadd a52 (qF w5 qy)]
  | _, _ => acc

section Prob

variable (P : Prob) (nb : NBox) (rb : RBox)

/-- `Rq_{ij}` (integer quadratics in `s`). -/
def rq (i j : ℕ) : Quad := nth (rotQ (rboxQ P.rden rb)).1 (3 * i + j) []

/-- The coefficients of `nden · p`: `cx + wx x₀`, `cy + wy x₁`, `nden`. -/
def cx : ℤ := (nb.l0 + nb.h0) / 2
def wx : ℤ := (nb.h0 - nb.l0) / 2
def cy : ℤ := (nb.l1 + nb.h1) / 2
def wy : ℤ := (nb.h1 - nb.l1) / 2

/-- `L = c0.den · β.den · kden`. -/
def LL : ℤ := (P.c0.den : ℤ) * P.beta.den * nb.kden

/-- `M` of the slot of `n` (times `4L`): `Σ_i nNP_i Rq_{ij}`. -/
def Mn (j : ℕ) : Quad × Quad × Quad :=
  let l := 4 * LL P nb
  (qlin (l * cx nb) (l * cy nb) (l * P.nden) (rq P rb 0 j) (rq P rb 1 j) (rq P rb 2 j),
   qsmul (l * wx nb) (rq P rb 0 j), qsmul (l * wy nb) (rq P rb 1 j))

/-- `M` of the slot of the face `f` (times `L`): `wP_f · Σ_i b_{f,i} Rq_{ij}`. -/
def Mf (f j : ℕ) : Quad × Quad × Quad :=
  let l := LL P nb
  let B := qlin (bI f 0) (bI f 1) (bI f 2) (rq P rb 0 j) (rq P rb 1 j) (rq P rb 2 j)
  let d := (bI 2 0 - bI f 0) * cx nb + (bI 2 1 - bI f 1) * cy nb + (bI 2 2 - bI f 2) * P.nden
  (qsmul (l * d) B, qsmul (l * ((bI 2 0 - bI f 0) * wx nb)) B, qsmul (l * ((bI 2 1 - bI f 1) * wy nb)) B)

/-- `W = Σ_t v_{t,j} · a_t` (six field elements: `1, x₀, x₁, s₁, s₂, s₃`). -/
def Wj (sl : List (ℕ × List ℤ)) (j : ℕ) : List FE :=
  (List.range 6).map fun k => sl.foldl (fun acc t =>
    fadd acc (fsmul (t.2.getD k 0) (vecGet (nth P.verts t.1 []) j P.nb))) (fzero P.nb)

/-- The twelve pairs `(W, M)`. -/
def pairs (sl : List (List (ℕ × List ℤ))) : List (List FE × (Quad × Quad × Quad)) :=
  (List.range 3).map (fun j => (Wj P (nth sl 0 []) j, Mn P nb rb j)) ++
  (List.range 3).map (fun j => (Wj P (nth sl 1 []) j, Mf P nb rb 0 j)) ++
  (List.range 3).map (fun j => (Wj P (nth sl 2 []) j, Mf P nb rb 1 j)) ++
  (List.range 3).map (fun j => (Wj P (nth sl 3 []) j, Mf P nb rb 3 j))

/-- The component `e` (`0 ↦ Q₁`, `1 ↦ Q_{x₀}`, `2 ↦ Q_{x₁}`). -/
def sel : ℕ → Quad × Quad × Quad → Quad
  | 0, m => m.1
  | 1, m => m.2.1
  | _, m => m.2.2

/-- The constant part `n`-affine factor `G = c0 μ + κ` (times `L · nden`), as `(G₁, G_{x₀}, G_{x₁})`. -/
def G (e : ℕ) : FE :=
  let bk : ℤ := (P.beta.den : ℤ) * nb.kden
  let ck : ℤ := (P.c0.den : ℤ) * nb.kden
  match e with
  | 0 => fadd (fadd (fsmul (bk * (cx nb - cy nb + P.nden)) P.c0.num)
      (fofInt P.nb ((P.c0.den : ℤ) * P.beta.den * nb.knum * P.nden))) (fsmul (ck * cy nb) P.beta.num)
  | 1 => fsmul (bk * wx nb) P.c0.num
  | _ => fadd (fsmul (-(bk * wy nb)) P.c0.num) (fsmul (ck * wy nb) P.beta.num)

/-- `−4 · QA · dv · N`. -/
def Nq (qa : ℕ) : Quad := qsmul (-(4 * (qa : ℤ) * P.dv)) (rotQ (rboxQ P.rden rb)).2

/-- `T k e = Σ_pairs W_k · M_e` (plus the constant part for `k = 0`). -/
def T (qa : ℕ) (sl : List (List (ℕ × List ℤ))) (k e : ℕ) : List FE :=
  (pairs P nb rb sl).foldl (fun acc p => vadd acc (qF (nth p.1 k []) (sel e p.2)))
    (if k = 0 then qF (G P nb e) (Nq P rb qa) else List.replicate 10 (fzero P.nb))

/-- The dense polynomial (90 coefficients) as a sparse one. -/
def fastPoly (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Poly :=
  let t := T P nb rb qa sl
  blk [0, 0] (cubS (t 0 0) (t 3 0) (t 4 0) (t 5 0)) ++
  blk [1, 0] (cubS (vadd (t 0 1) (t 1 0)) (t 3 1) (t 4 1) (t 5 1)) ++
  blk [0, 1] (cubS (vadd (t 0 2) (t 2 0)) (t 3 2) (t 4 2) (t 5 2)) ++
  blk [2, 0] (t 1 1) ++ blk [1, 1] (vadd (t 1 2) (t 2 1)) ++ blk [0, 2] (t 2 2)

/-- The rule of `mixLb` on the dense polynomial. -/
def mixLbFast (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : ℤ :=
  (fastPoly P nb rb qa sl).foldl (fun acc (e : Mono × FE) =>
    acc + monoLb (if e.1.all (· == 0) then 0 else if e.1.all (· % 2 == 0) then 1 else 2)
      (loHi P.sqb e.2)) 0

/-- `mixOk` with `mixLbFast`. -/
def mixOkFast (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Bool :=
  decide (0 < qa) && slotOk 5 qa P.verts.length (nth sl 0 []) &&
  slotOk 5 qa P.verts.length (nth sl 1 []) && slotOk 5 qa P.verts.length (nth sl 2 []) &&
  slotOk 5 qa P.verts.length (nth sl 3 []) && decide (0 < P.verts.length) &&
  decide (0 ≤ mixLbFast P nb rb qa sl)

/-- Only the polynomial part (for timing). -/
def lbOkFast (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Bool := decide (0 ≤ mixLbFast P nb rb qa sl)

/-- All eighteen `T k e` in one pass over the pairs. -/
def allT (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : List (List FE) :=
  let z := List.replicate 10 (fzero P.nb)
  let n := Nq P rb qa
  (pairs P nb rb sl).foldl addPair
    ([qF (G P nb 0) n, qF (G P nb 1) n, qF (G P nb 2) n] ++ List.replicate 15 z)

/-- `fastPoly` from `allT` (the same grid). -/
def fastPoly2 (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Poly :=
  match allT P nb rb qa sl with
  | [t00, t01, t02, t10, t11, t12, t20, t21, t22, t30, t31, t32, t40, t41, t42, t50, t51, t52] =>
    blk [0, 0] (cubS t00 t30 t40 t50) ++
    blk [1, 0] (cubS (vadd t01 t10) t31 t41 t51) ++
    blk [0, 1] (cubS (vadd t02 t20) t32 t42 t52) ++
    blk [2, 0] t11 ++ blk [1, 1] (vadd t12 t21) ++ blk [0, 2] t22
  | _ => []

def mixLbFast2 (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : ℤ :=
  (fastPoly2 P nb rb qa sl).foldl (fun acc (e : Mono × FE) =>
    acc + monoLb (if e.1.all (· == 0) then 0 else if e.1.all (· % 2 == 0) then 1 else 2)
      (loHi P.sqb e.2)) 0

def lbOkFast2 (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Bool := decide (0 ≤ mixLbFast2 P nb rb qa sl)

end Prob


/-! ## The packed version (Kronecker substitution, RD2h): one integer per field-valued quadratic -/

namespace Pack

open PackLean.RD2.MixFast

/-- `2 ^ n` as an integer (through `Nat.pow`). -/
def pw (n : ℕ) : ℤ := ((2 ^ n : ℕ) : ℤ)

/-- The slot of a monomial `(e₁, e₂, e₃)` of `s`: `e₁ + 4 e₂ + 16 e₃`; in the order of `cmon`. -/
def cidx : List ℕ := [0, 1, 4, 16, 2, 5, 17, 8, 20, 32, 3, 6, 18, 9, 21, 33, 12, 24, 36, 48]
def qidx : List ℕ := [0, 1, 4, 16, 2, 5, 17, 8, 20, 32]

/-- A field element packed: `Σ_i c_i 2^{iB}`. -/
def packFE (B : ℕ) (c : FE) : ℤ := c.foldr (fun a acc => a + acc * pw B) 0

/-- An integer quadratic packed: `Σ_r q_r 2^{S · qidx_r}`. -/
def packQ (S : ℕ) (q : Quad) : ℤ := (List.zip q qidx).foldl (fun acc t => acc + t.1 * pw (S * t.2)) 0

/-- The digit at the bit position `p` of `Y` (biased by `2^{B-1}`). -/
def digit (B Y p : ℕ) : ℤ := (((Y >>> p) % 2 ^ B : ℕ) : ℤ) - ((2 ^ (B - 1) : ℕ) : ℤ)

/-- The bias `Σ_{i < n} 2^{B-1} 2^{iB}`. -/
def bias (B n : ℕ) : ℕ := 2 ^ (B - 1) * ((2 ^ (n * B) - 1) / (2 ^ B - 1))

/-- The field element in the slot `idx` of the packed `X` (`nb` components). -/
def unFE (B nb Y idx : ℕ) : FE := (List.range nb).map fun i => digit B Y ((idx * nb + i) * B)

/-- A block of the grid from a packed cubic (`cnt = 20`) or quadratic (`cnt = 10`). -/
def blkP (B nb : ℕ) (e : List ℕ) (cnt : ℕ) (X : ℤ) : Poly :=
  let Y := (X + (bias B (49 * nb) : ℤ)).toNat
  List.zip ((cmon.take cnt).map fun m => e ++ m) ((cidx.take cnt).map fun i => unFE B nb Y i)

section Prob

variable (B : ℕ) (P : Prob) (nb : NBox) (rb : RBox)

def S : ℕ := P.nb * B

/-- `Rq_{ij}` packed. -/
def pR (i j : ℕ) : ℤ := packQ (S B P) (rq P rb i j)

/-- The packed `M` of the slot of `n` (times `4L`). -/
def Mn (j : ℕ) : ℤ × ℤ × ℤ :=
  let l := 4 * LL P nb
  (l * cx nb * pR B P rb 0 j + l * cy nb * pR B P rb 1 j + l * P.nden * pR B P rb 2 j,
   l * wx nb * pR B P rb 0 j, l * wy nb * pR B P rb 1 j)

/-- The packed `M` of the slot of the face `f` (times `L`). -/
def Mf (f j : ℕ) : ℤ × ℤ × ℤ :=
  let l := LL P nb
  let Bq := bI f 0 * pR B P rb 0 j + bI f 1 * pR B P rb 1 j + bI f 2 * pR B P rb 2 j
  let d := (bI 2 0 - bI f 0) * cx nb + (bI 2 1 - bI f 1) * cy nb + (bI 2 2 - bI f 2) * P.nden
  (l * d * Bq, l * ((bI 2 0 - bI f 0) * wx nb) * Bq, l * ((bI 2 1 - bI f 1) * wy nb) * Bq)

/-- The packed `W` (six integers). -/
def Wj (sl : List (ℕ × List ℤ)) (j : ℕ) : List ℤ :=
  sl.foldl (fun acc t =>
    let pv := packFE B (vecGet (nth P.verts t.1 []) j P.nb)
    List.zipWith (fun a c => a + c * pv) acc (t.2 ++ [0, 0, 0, 0, 0, 0])) [0, 0, 0, 0, 0, 0]

def pairs (sl : List (List (ℕ × List ℤ))) : List (List ℤ × (ℤ × ℤ × ℤ)) :=
  (List.range 3).map (fun j => (Wj B P (nth sl 0 []) j, Mn B P nb rb j)) ++
  (List.range 3).map (fun j => (Wj B P (nth sl 1 []) j, Mf B P nb rb 0 j)) ++
  (List.range 3).map (fun j => (Wj B P (nth sl 2 []) j, Mf B P nb rb 1 j)) ++
  (List.range 3).map (fun j => (Wj B P (nth sl 3 []) j, Mf B P nb rb 3 j))

/-- One pair added to the eighteen packed `T k e`. -/
def addPair (acc : List ℤ) (p : List ℤ × (ℤ × ℤ × ℤ)) : List ℤ :=
  match p.1, acc with
  | [w0, w1, w2, w3, w4, w5],
    [a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32, a40, a41, a42, a50, a51, a52] =>
    let q1 := p.2.1; let qx := p.2.2.1; let qy := p.2.2.2
    [a00 + w0 * q1, a01 + w0 * qx, a02 + w0 * qy, a10 + w1 * q1, a11 + w1 * qx, a12 + w1 * qy,
     a20 + w2 * q1, a21 + w2 * qx, a22 + w2 * qy, a30 + w3 * q1, a31 + w3 * qx, a32 + w3 * qy,
     a40 + w4 * q1, a41 + w4 * qx, a42 + w4 * qy, a50 + w5 * q1, a51 + w5 * qx, a52 + w5 * qy]
  | _, _ => acc

def allT (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : List ℤ :=
  let n := packQ (S B P) (Nq P rb qa)
  (pairs B P nb rb sl).foldl addPair
    ([packFE B (G P nb 0) * n, packFE B (G P nb 1) * n, packFE B (G P nb 2) * n] ++ List.replicate 15 0)

def fastPoly (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Poly :=
  let s := S B P
  match allT B P nb rb qa sl with
  | [t00, t01, t02, t10, t11, t12, t20, t21, t22, t30, t31, t32, t40, t41, t42, t50, t51, t52] =>
    blkP B P.nb [0, 0] 20 (t00 + t30 * pw s + t40 * pw (4 * s) + t50 * pw (16 * s)) ++
    blkP B P.nb [1, 0] 20 (t01 + t10 + t31 * pw s + t41 * pw (4 * s) + t51 * pw (16 * s)) ++
    blkP B P.nb [0, 1] 20 (t02 + t20 + t32 * pw s + t42 * pw (4 * s) + t52 * pw (16 * s)) ++
    blkP B P.nb [2, 0] 10 t11 ++ blkP B P.nb [1, 1] 10 (t12 + t21) ++ blkP B P.nb [0, 2] 10 t22
  | _ => []

def mixLb (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : ℤ :=
  (fastPoly B P nb rb qa sl).foldl (fun acc (e : Mono × FE) =>
    acc + monoLb (if e.1.all (· == 0) then 0 else if e.1.all (· % 2 == 0) then 1 else 2)
      (loHi P.sqb e.2)) 0

def lbOk (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Bool := decide (0 ≤ mixLb B P nb rb qa sl)

/-- `mixOk` with the packed lower bound. -/
def mixOk (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Bool :=
  decide (0 < qa) && slotOk 5 qa P.verts.length (nth sl 0 []) &&
  slotOk 5 qa P.verts.length (nth sl 1 []) && slotOk 5 qa P.verts.length (nth sl 2 []) &&
  slotOk 5 qa P.verts.length (nth sl 3 []) && decide (0 < P.verts.length) &&
  decide (0 ≤ mixLb B P nb rb qa sl)

end Prob

end Pack

/-! ## The packed version, one integer per component of the field (RD2h, the version for the proofs)

`Pack` above packs the components of the field too (two levels); here each component `i < nb` has its
own packed integer, so the decoding has one level only. -/

namespace Pack2

open PackLean.RD2.MixFast
open PackLean.RD2.MixFast.Pack (pw cidx qidx digit)

/-- An integer quadratic packed: `Σ_r q_r 2^{B · qidx_r}`. -/
def packQ (B : ℕ) (q : Quad) : ℤ := (List.zip q qidx).foldl (fun acc t => acc + t.1 * pw (B * t.2)) 0

/-- The bias `Σ_{j < 49} 2^{B-1} 2^{jB}`. -/
def bias (B : ℕ) : ℕ := Nat.ofDigits (2 ^ B) (List.replicate 49 (2 ^ (B - 1)))

/-- A block of the grid from the packed components (`cnt = 20` for a cubic, `10` for a quadratic). -/
def blkP (B : ℕ) (e : List ℕ) (cnt : ℕ) (Xs : List ℤ) : Poly :=
  let Ys := Xs.map fun X => (X + (bias B : ℤ)).toNat
  List.zip ((cmon.take cnt).map fun m => e ++ m) ((cidx.take cnt).map fun r => Ys.map fun Y => digit B Y (r * B))

/-- `a + w · q` componentwise. -/
def ac (a : List ℤ) (w : FE) (q : ℤ) : List ℤ := List.zipWith (fun x c => x + c * q) a w

/-- One pair added to the eighteen packed `T k e`. -/
def addPair (acc : List (List ℤ)) (p : List FE × (ℤ × ℤ × ℤ)) : List (List ℤ) :=
  match p.1, acc with
  | [w0, w1, w2, w3, w4, w5], [a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32, a40, a41, a42, a50, a51, a52] =>
    let q1 := p.2.1; let qx := p.2.2.1; let qy := p.2.2.2
    [ac a00 w0 q1, ac a01 w0 qx, ac a02 w0 qy, ac a10 w1 q1, ac a11 w1 qx, ac a12 w1 qy, ac a20 w2 q1, ac a21 w2 qx, ac a22 w2 qy, ac a30 w3 q1, ac a31 w3 qx, ac a32 w3 qy, ac a40 w4 q1, ac a41 w4 qx, ac a42 w4 qy, ac a50 w5 q1, ac a51 w5 qx, ac a52 w5 qy]
  | _, _ => acc

/-- `a + b·2^B + c·2^{4B} + d·2^{16B}` componentwise (the cubic from four quadratics). -/
def cub (B : ℕ) (a b c d : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (List.zipWith (fun x y => x + y * pw B) a b)
    (List.zipWith (fun x y => x * pw (4 * B) + y * pw (16 * B)) c d)

def iadd (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b

/-- The largest `|z|` in a list. -/
def amax (l : List ℤ) : ℕ := l.foldl (fun a z => max a z.natAbs) 0

/-- `M` packed. -/
def pM (B : ℕ) (m : Quad × Quad × Quad) : ℤ × ℤ × ℤ := (packQ B m.1, packQ B m.2.1, packQ B m.2.2)

/-- The largest entries of the `W` and of the `M` of the pairs. -/
def nW (prs : List (List FE × (Quad × Quad × Quad))) : ℕ :=
  prs.foldl (fun a p => max a (p.1.foldl (fun b f => max b (amax f)) 0)) 0
def nM (prs : List (List FE × (Quad × Quad × Quad))) : ℕ :=
  prs.foldl (fun a p => max a (max (amax p.2.1) (max (amax p.2.2.1) (amax p.2.2.2)))) 0

section Prob

variable (B : ℕ) (P : Prob) (nb : NBox) (rb : RBox)

/-- The pairs with `M` packed. -/
def pairs2 (sl : List (List (ℕ × List ℤ))) : List (List FE × (ℤ × ℤ × ℤ)) :=
  (pairs P nb rb sl).map fun p => (p.1, pM B p.2)

/-- **No overflow**: every coefficient of the grid is below `2^{B-1}` (a crude bound). -/
def bndOk (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Bool :=
  let prs := pairs P nb rb sl
  decide (8 * ((max (amax (G P nb 0)) (max (amax (G P nb 1)) (amax (G P nb 2)))) * amax (Nq P rb qa)
    + prs.length * (nW prs * nM prs)) < 2 ^ (B - 1))

def allT (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : List (List ℤ) :=
  let n := packQ B (Nq P rb qa)
  let z := List.replicate P.nb (0 : ℤ)
  (pairs2 B P nb rb sl).foldl addPair
    ([(G P nb 0).map (· * n), (G P nb 1).map (· * n), (G P nb 2).map (· * n)] ++ List.replicate 15 z)

def fastPoly (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Poly :=
  match allT B P nb rb qa sl with
  | [t00, t01, t02, t10, t11, t12, t20, t21, t22, t30, t31, t32, t40, t41, t42, t50, t51, t52] =>
    blkP B [0, 0] 20 (cub B t00 t30 t40 t50) ++
    blkP B [1, 0] 20 (cub B (iadd t01 t10) t31 t41 t51) ++
    blkP B [0, 1] 20 (cub B (iadd t02 t20) t32 t42 t52) ++
    blkP B [2, 0] 10 t11 ++ blkP B [1, 1] 10 (iadd t12 t21) ++ blkP B [0, 2] 10 t22
  | _ => []

def mixLb (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : ℤ :=
  (fastPoly B P nb rb qa sl).foldl (fun acc (e : Mono × FE) =>
    acc + monoLb (if e.1.all (· == 0) then 0 else if e.1.all (· % 2 == 0) then 1 else 2)
      (loHi P.sqb e.2)) 0

def lbOk (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Bool := decide (0 ≤ mixLb B P nb rb qa sl)

def mixOk (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Bool :=
  decide (0 < qa) && slotOk 5 qa P.verts.length (nth sl 0 []) &&
  slotOk 5 qa P.verts.length (nth sl 1 []) && slotOk 5 qa P.verts.length (nth sl 2 []) &&
  slotOk 5 qa P.verts.length (nth sl 3 []) && decide (0 < P.verts.length) &&
  bndOk B P nb rb qa sl && decide (0 ≤ mixLb B P nb rb qa sl)

end Prob

end Pack2

end PackLean.RD2.MixFast
