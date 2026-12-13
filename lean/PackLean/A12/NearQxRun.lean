import PackLean.A12.NearQx
import PackLean.D16.Core

/-!
# A12 F8 (part 2): the Bool of the near region around the exact centre (`nearRunX`)

Design: `plan/A12_design.md` §5 F8 and §16 (stage 3).  The leaf rule is the "first-order form" of M5 (a)
(cubindod): with `E = Σ w_k Φ_k(p*) = 0` exact (every used candidate has `Φ_k(p*) = 0`, the flag `ez`, proved
in `K` apart), the leaf asks

1. `A_j(p* + v) ≥ 0` for every used candidate (`lb7` of `faceSubV … 0` of the shifted `A_j`),
2. one of them `> 0` (so `Σ w_k G_k > 0`),
3. `(Σ w_k Φ_k(p* + v) − Σ w_k Φ_k(p*)) / ρ ≥ 0` (`lb7` of `faceSubV … 1` of the weighted sum),

on the seven-variable box `(q, s) × b`, where `(q, s)` is the fixed tiny box of `(p*, S₀)`.
`Φ_k = F⁰_k − s · G_k` with `F⁰_k`, `F⁰_k − G_k` the candidate polynomials of `D16.candPolys` built with
`S* = 0/1` and `S* = 1/1` (`CandAt.candPolys_val_split`).
-/

namespace PackLean.A12.NearX

open PackLean.D28 (FE fzero fone Mono Poly padd psmulZ pmul nth QF)
open PackLean.D16 (Prob Cand LBox lsplit faceList candPolys rotPoly candOk)

/-- The constants of the near region. `qlo`, `qhi`: the box of `(p*₀, p*₁, p*₂, S₀)` in units `1/D`;
`r1 = ρ₁ · D`. -/
structure NearC where
  D : Int
  qlo : List Int
  qhi : List Int
  r1 : Int
  dmax : Nat

inductive XTok where
  | split
  | leaf (ws : List (Nat × Nat))

/-- `P` with `S* := q`. -/
def withSB (P : Prob) (q : QF) : Prob := { P with sstar := q }

def F0P (P : Prob) (c : Cand) : Poly :=
  (candPolys (withSB P ⟨fzero P.nb, 1⟩) (rotPoly P.ps P.nb).1 (rotPoly P.ps P.nb).2 c).1
def F1P (P : Prob) (c : Cand) : Poly :=
  (candPolys (withSB P ⟨fone P.nb, 1⟩) (rotPoly P.ps P.nb).1 (rotPoly P.ps P.nb).2 c).1
def GP (P : Prob) (c : Cand) : Poly := padd (F0P P c) (psmulZ (-1) (F1P P c))
def AP (P : Prob) (c : Cand) : List Poly := (candPolys P (rotPoly P.ps P.nb).1 (rotPoly P.ps P.nb).2 c).2

/-- `Φ(q + v) = F⁰(q + v) − s · G(q + v)` in the seven variables. -/
def phi7 (P : Prob) (c : Cand) : Poly :=
  padd (shiftQV P.ps P.nb (F0P P c)) (psmulZ (-1) (pmul P.ps (v7 P.nb 3) (shiftQV P.ps P.nb (GP P c))))

def A7 (P : Prob) (c : Cand) : List Poly := (AP P c).map (shiftQV P.ps P.nb)

/-- The polynomials of one face: `(Φ` with `drop = 1`, the `A_j` with `drop = 0)`. -/
def cfX (P : Prob) (cands : List Cand) (i : Nat) (sg : Int) : List (Poly × List Poly) :=
  cands.map (fun c => (faceSubV i sg 1 (phi7 P c), (A7 P c).map (faceSubV i sg 0)))

def lbNonneg (sqb : List (Int × Int)) (X : NearC) (H : Poly) (lo hi : List Int) : Bool :=
  match lb7 sqb X.D X.dmax H lo hi with
  | some v => decide (0 ≤ v)
  | none => false

def lbPosX (sqb : List (Int × Int)) (X : NearC) (H : Poly) (lo hi : List Int) : Bool :=
  match lb7 sqb X.D X.dmax H lo hi with
  | some v => decide (0 < v)
  | none => false

/-- A leaf (the box `b` of `(ρ, a₁, a₂)`, weights `ws`). -/
def leafOkX (P : Prob) (X : NearC) (ez : List Bool) (cf : List (Poly × List Poly)) (b : LBox)
    (ws : List (Nat × Nat)) : Bool :=
  let lo := X.qlo ++ b.lo
  let hi := X.qhi ++ b.hi
  !ws.isEmpty &&
  ws.all (fun (x : Nat × Nat) => decide (x.1 < cf.length) && decide (0 < x.2) && nth ez x.1 false) &&
  ws.all (fun (x : Nat × Nat) => (nth cf x.1 ([], [])).2.length == 3 &&
    (nth cf x.1 ([], [])).2.all (fun a => lbNonneg P.sqb X a lo hi)) &&
  ws.any (fun (x : Nat × Nat) => (nth cf x.1 ([], [])).2.any (fun a => lbPosX P.sqb X a lo hi)) &&
  lbNonneg P.sqb X (wsum7 ws (cf.map (fun y => y.1))) lo hi

structure XState where
  stack : List LBox
  ok : Bool

def boxWfX (b : LBox) : Bool :=
  b.lo.length == 3 && b.hi.length == 3 &&
  (List.zipWith (fun l h => decide (l < h) && (h - l) % 2 == 0) b.lo b.hi).all id

def xstep (P : Prob) (X : NearC) (ez : List Bool) (cf : List (Poly × List Poly)) (s : XState) (t : XTok) :
    XState :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    match t with
    | .split =>
      let (c1, c2) := lsplit b
      { s with stack := c1 :: c2 :: rest,
               ok := s.ok && (List.zipWith (fun l h => decide (h - l > 2)) b.lo b.hi).any id }
    | .leaf ws => { stack := rest, ok := s.ok && boxWfX b && leafOkX P X ez cf b ws }

def rootX (X : NearC) : LBox := ⟨[0, -X.D, -X.D], [X.r1, X.D, X.D]⟩

def runX (P : Prob) (X : NearC) (cands : List Cand) (ez : List Bool) (x : (Nat × Int) × List XTok) : XState :=
  x.2.foldl (xstep P X ez (cfX P cands x.1.1 x.1.2)) ⟨[rootX X], true⟩

/-- The `(q, s)` box: four entries, `lo ≤ hi`, even widths. -/
def qboxOk (X : NearC) : Bool :=
  X.qlo.length == 4 && X.qhi.length == 4 &&
  (List.zipWith (fun l h => decide (l ≤ h) && (h - l) % 2 == 0) X.qlo X.qhi).all id

/-- **The near region.** -/
def nearRunX (P : Prob) (X : NearC) (cands : List Cand) (ez : List Bool) (faces : List (List XTok)) : Bool :=
  decide (0 < X.D) && decide (0 < X.r1) && qboxOk X && cands.all (candOk P) && faces.length == 6 &&
  (List.zip faceList faces).all (fun x => (runX P X cands ez x).ok && (runX P X cands ez x).stack.isEmpty)

/-- One face of the near region (for checking the faces one at a time). -/
def faceOkX (P : Prob) (X : NearC) (cands : List Cand) (ez : List Bool) (i : Nat) (sg : Int) (toks : List XTok) :
    Bool :=
  (runX P X cands ez ((i, sg), toks)).ok && (runX P X cands ez ((i, sg), toks)).stack.isEmpty

/-- The head of `nearRunX` (everything but the six faces). -/
def nearHeadX (P : Prob) (X : NearC) (cands : List Cand) : Bool :=
  decide (0 < X.D) && decide (0 < X.r1) && qboxOk X && cands.all (candOk P)

/-- The quarter `(a, b)` of the root box (`lsplit` once, then `lsplit` the half `a`; `a, b ∈ {0, 1}`). -/
def quadX (X : NearC) (a b : Nat) : LBox :=
  let h := lsplit (rootX X)
  let c := if a == 0 then h.1 else h.2
  if b == 0 then (lsplit c).1 else (lsplit c).2

/-- The cheap part of a face with the fixed tree `[split, split, ℓ, ℓ, split, ℓ, ℓ]`: the three splits
are allowed and the four quarters are well formed. -/
def quadsOkX (X : NearC) : Bool :=
  (List.zipWith (fun l h => decide (h - l > 2)) (rootX X).lo (rootX X).hi).any id &&
  (List.zipWith (fun l h => decide (h - l > 2)) (lsplit (rootX X)).1.lo (lsplit (rootX X)).1.hi).any id &&
  (List.zipWith (fun l h => decide (h - l > 2)) (lsplit (rootX X)).2.lo (lsplit (rootX X)).2.hi).any id &&
  boxWfX (quadX X 0 0) && boxWfX (quadX X 0 1) && boxWfX (quadX X 1 0) && boxWfX (quadX X 1 1)

/-- **One face from its four leaves** (so each leaf can be checked in a file of its own). -/
theorem faceOkX_four {P : Prob} {X : NearC} {cands : List Cand} {ez : List Bool} {i : Nat} {sg : Int}
    {w0 w1 w2 w3 : List (Nat × Nat)} (hq : quadsOkX X = true)
    (h0 : leafOkX P X ez (cfX P cands i sg) (quadX X 0 0) w0 = true)
    (h1 : leafOkX P X ez (cfX P cands i sg) (quadX X 0 1) w1 = true)
    (h2 : leafOkX P X ez (cfX P cands i sg) (quadX X 1 0) w2 = true)
    (h3 : leafOkX P X ez (cfX P cands i sg) (quadX X 1 1) w3 = true) :
    faceOkX P X cands ez i sg [.split, .split, .leaf w0, .leaf w1, .split, .leaf w2, .leaf w3] = true := by
  simp only [quadsOkX, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨⟨⟨s0, s1⟩, s2⟩, b0⟩, b1⟩, b2⟩, b3⟩ := hq
  simp only [quadX, beq_self_eq_true, ite_true, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true,
    ite_false] at b0 b1 b2 b3 h0 h1 h2 h3
  simp only [faceOkX, runX, List.foldl, xstep, rootX] at *
  simp [s1, s2, b0, b1, b2, b3, h0, h1, h2, h3]
  simpa using s0

theorem nearRunX_of {P : Prob} {X : NearC} {cands : List Cand} {ez : List Bool} {t0 t1 t2 t3 t4 t5 : List XTok}
    (hh : nearHeadX P X cands = true)
    (f0 : faceOkX P X cands ez 0 1 t0 = true) (f1 : faceOkX P X cands ez 0 (-1) t1 = true)
    (f2 : faceOkX P X cands ez 1 1 t2 = true) (f3 : faceOkX P X cands ez 1 (-1) t3 = true)
    (f4 : faceOkX P X cands ez 2 1 t4 = true) (f5 : faceOkX P X cands ez 2 (-1) t5 = true) :
    nearRunX P X cands ez [t0, t1, t2, t3, t4, t5] = true := by
  simp only [nearHeadX, Bool.and_eq_true] at hh
  simp only [faceOkX] at f0 f1 f2 f3 f4 f5
  simp only [nearRunX, hh, faceList, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    f0, f1, f2, f3, f4, f5, Bool.and_true, Bool.true_and, List.length_cons, List.length_nil]
  rfl

end PackLean.A12.NearX
