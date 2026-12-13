import PackLean.A12.NearS

/-!
# A12f stage 4: the Bool of the near region with second-order leaves (`nearRunS2`)

Design: `plan/A12f_design.md` §15.6 (A12f plan 7), with the review §16.4 (remark 2: `H2Of` is built from
`faceSub … 2` of `F0S` and `GS` separately, so that only `pEval` is used for linearity).  **No Mathlib**.
`NearS.lean` is not changed: the items `cfS`, the thresholds `thrPhi` and the first-order leaf `leafOkS` are reused.

* A tree token carries the axis of a split (`split ax`, `ax < 3`, width `> 2` on that axis): the trees of P1k
  choose the axis freely (§15.1).
* `leaf ws` is the first-order leaf `leafOkS` (unchanged).
* `leafW j` is a second-order leaf with the weights `Wl[j]` of a W group (the weights are not written by the leaf):
  the A-side of `leafOkS` (`leafOkA`) and `shiftLb3 (Σ c_k H2_k) ≥ Σ c_k T^Φ_k` with
  `H2_k = D · faceSub i sg 2 F⁰_k − Ŝnum · faceSub i sg 2 G_k`.  The threshold is the same `thrPhi` (Lf6).
  Its meaning needs `Σ_k c_k ∇Φ_k(p*; S₀) = 0` (gradZero, the hypothesis `hgz` of `nearS2_main`, shown in `K`).
-/

namespace PackLean.A12.NearS

open PackLean.D28 (FE fzero fone fsmul Mono Poly padd psum psmulZ nth QF loHi)
open PackLean.D16 (Prob Cand LBox candPolys rotPoly faceSub shiftLb3 faceList candOk)

inductive STok2 where
  | split (ax : Nat)
  | leaf (ws : List (Nat × Nat))
  | leafW (j : Nat)

/-- `D · faceSub i sg 2 F⁰ − Ŝnum · faceSub i sg 2 G`: `ρ² · H2(y) = D·Φ̂(v) − D·Φ̂(0) − D·lin₀Φ̂(v)`. -/
def H2Of (P : Prob) (X : SC) (i : Nat) (sg : Int) (c : Cand) : Poly :=
  padd (psmulZ X.D (faceSub i sg 2 (F0S P c))) (psmulZ (-(shatN X)) (faceSub i sg 2 (GS P c)))

/-- The partial derivative in `x_i` (Lf5 (b)): `(m, a) ↦ (m − e_i, m_i · a)`, monomials with `m_i = 0` dropped.
Used only on the `K` side (gradZero) and in the hypothesis `hgz` of `nearS2_main`; the leaves do not use it. -/
def pder (i : Nat) (p : Poly) : Poly :=
  p.filterMap (fun (x : Mono × FE) =>
    if nth x.1 i 0 == 0 then none else some (x.1.set i (nth x.1 i 0 - 1), fsmul ((nth x.1 i 0 : Nat) : Int) x.2))

def cfS2 (P : Prob) (X : SC) (cands : List Cand) (i : Nat) (sg : Int) : List Poly := cands.map (H2Of P X i sg)

def wsum2 (ws : List (Nat × Nat)) (cw : List Poly) : Poly :=
  psum (ws.map (fun (x : Nat × Nat) => psmulZ (x.2 : Int) (nth cw x.1 [])))

/-- The A-side of `leafOkS` (`leafOkS = leafOkA && lbGe …`, `leafOkS_eq`). -/
def leafOkA (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (b : LBox) (ws : List (Nat × Nat)) : Bool :=
  !ws.isEmpty &&
  ws.all (fun (x : Nat × Nat) => decide (x.1 < cf.length) && decide (0 < x.2) && nth ez x.1 false) &&
  ws.all (fun (x : Nat × Nat) =>
    (nth cf x.1 item0).As.length == 3 && (nth cf x.1 item0).tA.length == 3 &&
    (List.zip (nth cf x.1 item0).As (nth cf x.1 item0).tA).all (fun (y : Poly × Int) => lbGe P X y.1 b y.2)) &&
  ws.any (fun (x : Nat × Nat) =>
    (List.zip (nth cf x.1 item0).As (nth cf x.1 item0).tA).any (fun (y : Poly × Int) => lbGt P X y.1 b y.2))

theorem leafOkS_eq (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (b : LBox) (ws : List (Nat × Nat)) :
    leafOkS P X ez cf b ws = (leafOkA P X ez cf b ws && lbGe P X (wsumS ws cf) b (wthr ws cf)) := rfl

/-- A second-order leaf with the weights `ws` of a W group. -/
def leafOkW (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (b : LBox)
    (ws : List (Nat × Nat)) : Bool :=
  leafOkA P X ez cf b ws && cw.length == cf.length && lbGe P X (wsum2 ws cw) b (wthr ws cf)

/-- Halve the box on the axis `ax` (lower half first). -/
def lsplitAx (ax : Nat) (b : LBox) : LBox × LBox :=
  let mid := (nth b.lo ax 0 + nth b.hi ax 0) / 2
  (⟨b.lo, b.hi.set ax mid⟩, ⟨b.lo.set ax mid, b.hi⟩)

def sstep2 (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (Wl : List (List (Nat × Nat)))
    (s : SState) (t : STok2) : SState :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    match t with
    | .split ax =>
      let (c1, c2) := lsplitAx ax b
      { s with stack := c1 :: c2 :: rest,
               ok := s.ok && decide (ax < 3) && decide (nth b.hi ax 0 - nth b.lo ax 0 > 2) }
    | .leaf ws => { stack := rest, ok := s.ok && boxWfS b && leafOkS P X ez cf b ws }
    | .leafW j => { stack := rest, ok := s.ok && decide (j < Wl.length) && boxWfS b &&
                      leafOkW P X ez cf cw b (nth Wl j []) }

/-- One face with the items `cf` and `cw` as arguments (literal tables in a check). -/
def faceOkS2 (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (Wl : List (List (Nat × Nat)))
    (toks : List STok2) : Bool :=
  (toks.foldl (sstep2 P X ez cf cw Wl) ⟨[rootS X], true⟩).ok &&
    (toks.foldl (sstep2 P X ez cf cw Wl) ⟨[rootS X], true⟩).stack.isEmpty

/-- The head of `nearRunS` and the W groups: non-empty, indices `< cands.length`, positive weights. -/
def headS2 (P : Prob) (X : SC) (cands : List Cand) (Wl : List (List (Nat × Nat))) : Bool :=
  headS P X cands &&
  Wl.all (fun ws => !ws.isEmpty && ws.all (fun (x : Nat × Nat) => decide (x.1 < cands.length) && decide (0 < x.2)))

/-- **The near region with second-order leaves.** -/
def nearRunS2 (P : Prob) (X : SC) (cands : List Cand) (ez : List Bool) (Wl : List (List (Nat × Nat)))
    (faces : List (List STok2)) : Bool :=
  headS2 P X cands Wl && faces.length == 6 &&
  (List.zip faceList faces).all (fun x =>
    faceOkS2 P X ez (cfS P X cands x.1.1 x.1.2) (cfS2 P X cands x.1.1 x.1.2) Wl x.2)

theorem nearRunS2_of {P : Prob} {X : SC} {cands : List Cand} {ez : List Bool} {Wl : List (List (Nat × Nat))}
    {t0 t1 t2 t3 t4 t5 : List STok2}
    (hh : headS2 P X cands Wl = true)
    (f0 : faceOkS2 P X ez (cfS P X cands 0 1) (cfS2 P X cands 0 1) Wl t0 = true)
    (f1 : faceOkS2 P X ez (cfS P X cands 0 (-1)) (cfS2 P X cands 0 (-1)) Wl t1 = true)
    (f2 : faceOkS2 P X ez (cfS P X cands 1 1) (cfS2 P X cands 1 1) Wl t2 = true)
    (f3 : faceOkS2 P X ez (cfS P X cands 1 (-1)) (cfS2 P X cands 1 (-1)) Wl t3 = true)
    (f4 : faceOkS2 P X ez (cfS P X cands 2 1) (cfS2 P X cands 2 1) Wl t4 = true)
    (f5 : faceOkS2 P X ez (cfS P X cands 2 (-1)) (cfS2 P X cands 2 (-1)) Wl t5 = true) :
    nearRunS2 P X cands ez Wl [t0, t1, t2, t3, t4, t5] = true := by
  simp only [nearRunS2, hh, faceList, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    f0, f1, f2, f3, f4, f5, Bool.and_true, Bool.true_and, List.length_cons, List.length_nil]
  rfl

/-! ## Segments (as `NearS`): key = the stack -/

open PackLean.Formal.KSeg

theorem s2StepMono (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly)
    (Wl : List (List (Nat × Nat))) : StepMono (sstep2 P X ez cf cw Wl) sOk := by
  intro s t h
  unfold sOk sstep2 at *
  split at h
  · simp at h
  · split at h <;> simp_all

theorem s2StepKeyed (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly)
    (Wl : List (List (Nat × Nat))) : StepKeyed (sstep2 P X ez cf cw Wl) sOk sKey := by
  intro s s' t h h' hk
  cases s; cases s'
  simp only [sOk, sKey] at h h' hk
  subst h h' hk
  exact ⟨rfl, rfl⟩

def segChkS2 (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (Wl : List (List (Nat × Nat)))
    (k : List LBox) (ts : List STok2) (k' : List LBox) : Bool :=
  let s := ts.foldl (sstep2 P X ez cf cw Wl) (sInit k)
  s.ok && decide (sKey s = k')

theorem segOkS2_of {P : Prob} {X : SC} {ez : List Bool} {cf : List Item} {cw : List Poly}
    {Wl : List (List (Nat × Nat))} {k : List LBox} {ts : List STok2} {k' : List LBox}
    (h : segChkS2 P X ez cf cw Wl k ts k' = true) :
    SegOk (sstep2 P X ez cf cw Wl) sOk sKey sInit k ts k' := by
  unfold segChkS2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem segS2_append {P : Prob} {X : SC} {ez : List Bool} {cf : List Item} {cw : List Poly}
    {Wl : List (List (Nat × Nat))} {a b c : List LBox} {t1 t2 : List STok2}
    (h1 : SegOk (sstep2 P X ez cf cw Wl) sOk sKey sInit a t1 b)
    (h2 : SegOk (sstep2 P X ez cf cw Wl) sOk sKey sInit b t2 c) :
    SegOk (sstep2 P X ez cf cw Wl) sOk sKey sInit a (t1 ++ t2) c :=
  SegOk.append (s2StepMono P X ez cf cw Wl) (s2StepKeyed P X ez cf cw Wl) sInitOk h1 h2

theorem faceOkS2_of {P : Prob} {X : SC} {ez : List Bool} {cf : List Item} {cw : List Poly}
    {Wl : List (List (Nat × Nat))} {ts : List STok2}
    (h : SegOk (sstep2 P X ez cf cw Wl) sOk sKey sInit [rootS X] ts []) : faceOkS2 P X ez cf cw Wl ts = true := by
  obtain ⟨h1, h2⟩ := h
  unfold sInit sOk at h1
  unfold sInit sKey at h2
  unfold faceOkS2
  simp [h1, h2]

end PackLean.A12.NearS
