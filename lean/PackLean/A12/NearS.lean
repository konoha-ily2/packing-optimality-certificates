import PackLean.D16.Core
import PackLean.Formal.KSeg

/-!
# A12f stage 1: the Bool of the near region with a surrogate polynomial and thresholds (`nearRunS`)

Design: `plan/A12f_design.md` §5.2–5.4 and §10 (5).  **No Mathlib**: only `D16.Core` and `Formal.KSeg`.
The meaning is in `A12/NearSSound.lean` (`nearS_main`, same hypotheses and conclusion as `NearX.nearX_main`).

* Three variables only.  For a candidate `c`: `F⁰ = F0S`, `G = GS` (the same polynomials as `NearX.F0P`,
  `NearX.GP`), `A_j = AS` (`NearX.AP`).  The surrogate `D · Φ̂ = D · F⁰ − Ŝnum · G` (centre `0`,
  `Ŝnum = (qlo₃ + qhi₃) / 2`), `H = faceSub i sg 1 (D · Φ̂)`, `A′_j = faceSub i sg 0 A_j`.
* Thresholds (integers, rounded up; `U(a) = max(|lo|, |hi|)` of `loHi`, `E = max_{i<3} max(|qloᵢ|, |qhiᵢ|)`,
  `Sm = max(|qlo₃|, |qhi₃|)`, `dl = (qhi₃ − qlo₃) / 2`, `N₁U = Σ U`, `N₂U = Σ 2^{|α|} U`):
  `T^Φ = D⁸·E·N₂U(F⁰) + D⁷·E·Sm·N₂U(G) + D⁸·dl·N₁U(G)`, `T^A = D⁷·E·N₂U(A)`.
* The leaf: every used candidate has its three `A′` with `shiftLb3 ≥ T^A` (one `>`), and
  `shiftLb3 (Σ w_k H_k) ≥ Σ w_k T^Φ_k`.
* The items of a face are an argument `cf` of the walk (`faceOkS`), so that a check can use a literal table
  `Tab` and one equation `Tab = cfS …` (`decide +kernel` once); `nearRunS` uses `cfS`.
* The head checks `ε ≤ 1` (`E ≤ D`) and `ρ₁ ≤ 1` (`r1 ≤ D`), used by Lf1.
-/

namespace PackLean.A12.NearS

open PackLean.D28 (FE fzero fone Mono Poly padd psum psmulZ nth QF loHi)
open PackLean.D16 (Prob Cand LBox lsplit candPolys rotPoly faceSub shiftLb3 faceList candOk)

/-- The constants of the near region (the fields of `NearX.NearC` without `dmax`). `qlo`, `qhi`: the box of
`(p*₀, p*₁, p*₂, S₀)` in units `1/D`; `r1 = ρ₁ · D`. -/
structure SC where
  D : Int
  qlo : List Int
  qhi : List Int
  r1 : Int

inductive STok where
  | split
  | leaf (ws : List (Nat × Nat))

def withSB (P : Prob) (q : QF) : Prob := { P with sstar := q }

def F0S (P : Prob) (c : Cand) : Poly :=
  (candPolys (withSB P ⟨fzero P.nb, 1⟩) (rotPoly P.ps P.nb).1 (rotPoly P.ps P.nb).2 c).1
def F1S (P : Prob) (c : Cand) : Poly :=
  (candPolys (withSB P ⟨fone P.nb, 1⟩) (rotPoly P.ps P.nb).1 (rotPoly P.ps P.nb).2 c).1
def GS (P : Prob) (c : Cand) : Poly := padd (F0S P c) (psmulZ (-1) (F1S P c))
def AS (P : Prob) (c : Cand) : List Poly := (candPolys P (rotPoly P.ps P.nb).1 (rotPoly P.ps P.nb).2 c).2

/-! ## Thresholds -/

/-- `Kb · |a|` from above. -/
def uB (sqb : List (Int × Int)) (a : FE) : Int :=
  max ((loHi sqb a).1.natAbs : Int) ((loHi sqb a).2.natAbs : Int)

def mdeg (m : Mono) : Nat := m.foldl (· + ·) 0

def n1U (sqb : List (Int × Int)) (p : Poly) : Int := (p.map (fun e => uB sqb e.2)).sum
def n2U (sqb : List (Int × Int)) (p : Poly) : Int := (p.map (fun e => 2 ^ (mdeg e.1) * uB sqb e.2)).sum

def aM (X : SC) (i : Nat) : Int := max ((nth X.qlo i 0).natAbs : Int) ((nth X.qhi i 0).natAbs : Int)
def epsN (X : SC) : Int := max (max (aM X 0) (aM X 1)) (aM X 2)
def smaxN (X : SC) : Int := aM X 3
/-- Half width of the `S₀` box. Correct (exact `/ 2`) only under `qboxOkS` (even width); `headS` checks it. -/
def dlN (X : SC) : Int := (nth X.qhi 3 0 - nth X.qlo 3 0) / 2
/-- Midpoint `Ŝnum` of the `S₀` box. Correct (exact `/ 2`) only under `qboxOkS` (even width); `headS` checks it. -/
def shatN (X : SC) : Int := (nth X.qlo 3 0 + nth X.qhi 3 0) / 2

def thrPhi (sqb : List (Int × Int)) (X : SC) (F G : Poly) : Int :=
  X.D ^ 8 * epsN X * n2U sqb F + X.D ^ 7 * epsN X * smaxN X * n2U sqb G + X.D ^ 8 * dlN X * n1U sqb G

def thrA (sqb : List (Int × Int)) (X : SC) (A : Poly) : Int := X.D ^ 7 * epsN X * n2U sqb A

/-! ## Items and the leaf -/

/-- The item of one candidate on face `(i, sg)`: `(H, [A′], T^Φ, [T^A])`. -/
structure Item where
  H : Poly
  As : List Poly
  tP : Int
  tA : List Int
  deriving DecidableEq

def item0 : Item := ⟨[], [], 0, []⟩

/-- `D · Φ̂ = D · F⁰ − Ŝnum · G`. -/
def phiHat (P : Prob) (X : SC) (c : Cand) : Poly := padd (psmulZ X.D (F0S P c)) (psmulZ (-(shatN X)) (GS P c))

def itemOf (P : Prob) (X : SC) (i : Nat) (sg : Int) (c : Cand) : Item :=
  { H := faceSub i sg 1 (phiHat P X c),
    As := (AS P c).map (faceSub i sg 0),
    tP := thrPhi P.sqb X (F0S P c) (GS P c),
    tA := (AS P c).map (thrA P.sqb X) }

def cfS (P : Prob) (X : SC) (cands : List Cand) (i : Nat) (sg : Int) : List Item := cands.map (itemOf P X i sg)

def lbGe (P : Prob) (X : SC) (H : Poly) (b : LBox) (t : Int) : Bool :=
  match shiftLb3 P X.D H b.lo b.hi with
  | some v => decide (t ≤ v)
  | none => false

def lbGt (P : Prob) (X : SC) (H : Poly) (b : LBox) (t : Int) : Bool :=
  match shiftLb3 P X.D H b.lo b.hi with
  | some v => decide (t < v)
  | none => false

def wsumS (ws : List (Nat × Nat)) (cf : List Item) : Poly :=
  psum (ws.map (fun (x : Nat × Nat) => psmulZ (x.2 : Int) (nth cf x.1 item0).H))

def wthr (ws : List (Nat × Nat)) (cf : List Item) : Int :=
  (ws.map (fun (x : Nat × Nat) => (x.2 : Int) * (nth cf x.1 item0).tP)).sum

/-- A leaf (the box `b` of `(ρ, a₁, a₂)` in units `1/D`, weights `ws`). -/
def leafOkS (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (b : LBox) (ws : List (Nat × Nat)) : Bool :=
  !ws.isEmpty &&
  ws.all (fun (x : Nat × Nat) => decide (x.1 < cf.length) && decide (0 < x.2) && nth ez x.1 false) &&
  ws.all (fun (x : Nat × Nat) =>
    (nth cf x.1 item0).As.length == 3 && (nth cf x.1 item0).tA.length == 3 &&
    (List.zip (nth cf x.1 item0).As (nth cf x.1 item0).tA).all (fun (y : Poly × Int) => lbGe P X y.1 b y.2)) &&
  ws.any (fun (x : Nat × Nat) =>
    (List.zip (nth cf x.1 item0).As (nth cf x.1 item0).tA).any (fun (y : Poly × Int) => lbGt P X y.1 b y.2)) &&
  lbGe P X (wsumS ws cf) b (wthr ws cf)

/-! ## The tree of a face -/

structure SState where
  stack : List LBox
  ok : Bool

def boxWfS (b : LBox) : Bool :=
  b.lo.length == 3 && b.hi.length == 3 &&
  (List.zipWith (fun l h => decide (l < h) && (h - l) % 2 == 0) b.lo b.hi).all id

def sstep (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (s : SState) (t : STok) : SState :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    match t with
    | .split =>
      let (c1, c2) := lsplit b
      { s with stack := c1 :: c2 :: rest,
               ok := s.ok && (List.zipWith (fun l h => decide (h - l > 2)) b.lo b.hi).any id }
    | .leaf ws => { stack := rest, ok := s.ok && boxWfS b && leafOkS P X ez cf b ws }

def rootS (X : SC) : LBox := ⟨[0, -X.D, -X.D], [X.r1, X.D, X.D]⟩

/-- One face with the items `cf` as an argument. -/
def faceOkS (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (toks : List STok) : Bool :=
  (toks.foldl (sstep P X ez cf) ⟨[rootS X], true⟩).ok && (toks.foldl (sstep P X ez cf) ⟨[rootS X], true⟩).stack.isEmpty

/-- The `(q, s)` box: four entries, `lo ≤ hi`, even widths. -/
def qboxOkS (X : SC) : Bool :=
  X.qlo.length == 4 && X.qhi.length == 4 &&
  (List.zipWith (fun l h => decide (l ≤ h) && (h - l) % 2 == 0) X.qlo X.qhi).all id

/-- The head: `0 < D`, `0 < r1 ≤ D` (`ρ₁ ≤ 1`), `E ≤ D` (`ε ≤ 1`), the `(q, s)` box, the candidates. -/
def headS (P : Prob) (X : SC) (cands : List Cand) : Bool :=
  decide (0 < X.D) && decide (0 < X.r1) && decide (X.r1 ≤ X.D) && decide (epsN X ≤ X.D) && qboxOkS X &&
  cands.all (candOk P)

/-- **The near region.** -/
def nearRunS (P : Prob) (X : SC) (cands : List Cand) (ez : List Bool) (faces : List (List STok)) : Bool :=
  headS P X cands && faces.length == 6 &&
  (List.zip faceList faces).all (fun x => faceOkS P X ez (cfS P X cands x.1.1 x.1.2) x.2)

theorem nearRunS_of {P : Prob} {X : SC} {cands : List Cand} {ez : List Bool} {t0 t1 t2 t3 t4 t5 : List STok}
    (hh : headS P X cands = true)
    (f0 : faceOkS P X ez (cfS P X cands 0 1) t0 = true) (f1 : faceOkS P X ez (cfS P X cands 0 (-1)) t1 = true)
    (f2 : faceOkS P X ez (cfS P X cands 1 1) t2 = true) (f3 : faceOkS P X ez (cfS P X cands 1 (-1)) t3 = true)
    (f4 : faceOkS P X ez (cfS P X cands 2 1) t4 = true) (f5 : faceOkS P X ez (cfS P X cands 2 (-1)) t5 = true) :
    nearRunS P X cands ez [t0, t1, t2, t3, t4, t5] = true := by
  simp only [nearRunS, hh, faceList, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    f0, f1, f2, f3, f4, f5, Bool.and_true, Bool.true_and, List.length_cons, List.length_nil]
  rfl

/-! ## Segments (`Formal/KSeg`, as `D44/KSegQ.lean`): key = the stack -/

open PackLean.Formal.KSeg

deriving instance DecidableEq for PackLean.D16.LBox

def sOk (s : SState) : Bool := s.ok
def sKey (s : SState) : List LBox := s.stack
def sInit (k : List LBox) : SState := ⟨k, true⟩

theorem sStepMono (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) : StepMono (sstep P X ez cf) sOk := by
  intro s t h
  unfold sOk sstep at *
  split at h
  · simp at h
  · split at h <;> simp_all

theorem sStepKeyed (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) : StepKeyed (sstep P X ez cf) sOk sKey := by
  intro s s' t h h' hk
  cases s; cases s'
  simp only [sOk, sKey] at h h' hk
  subst h h' hk
  exact ⟨rfl, rfl⟩

theorem sInitOk : InitOk sOk sKey sInit := fun _ => ⟨rfl, rfl⟩

/-- The check of a segment (the decidable form of `SegOk`): from the stack `k`, the tokens `ts` keep the flag
and leave the stack `k'`. -/
def segChkS (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (k : List LBox) (ts : List STok)
    (k' : List LBox) : Bool :=
  let s := ts.foldl (sstep P X ez cf) (sInit k)
  s.ok && decide (sKey s = k')

theorem segOkS_of {P : Prob} {X : SC} {ez : List Bool} {cf : List Item} {k : List LBox} {ts : List STok}
    {k' : List LBox} (h : segChkS P X ez cf k ts k' = true) :
    SegOk (sstep P X ez cf) sOk sKey sInit k ts k' := by
  unfold segChkS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem segS_append {P : Prob} {X : SC} {ez : List Bool} {cf : List Item} {a b c : List LBox}
    {t1 t2 : List STok}
    (h1 : SegOk (sstep P X ez cf) sOk sKey sInit a t1 b) (h2 : SegOk (sstep P X ez cf) sOk sKey sInit b t2 c) :
    SegOk (sstep P X ez cf) sOk sKey sInit a (t1 ++ t2) c :=
  SegOk.append (sStepMono P X ez cf) (sStepKeyed P X ez cf) sInitOk h1 h2

theorem faceOkS_of {P : Prob} {X : SC} {ez : List Bool} {cf : List Item} {ts : List STok}
    (h : SegOk (sstep P X ez cf) sOk sKey sInit [rootS X] ts []) : faceOkS P X ez cf ts = true := by
  obtain ⟨h1, h2⟩ := h
  unfold sInit sOk at h1
  unfold sInit sKey at h2
  unfold faceOkS
  simp [h1, h2]

end PackLean.A12.NearS
