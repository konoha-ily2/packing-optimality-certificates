import PackLean.A12.NearS2

/-!
# A12g: the Bool of the near region with second-order leaves and approximate weights (`nearRunS3`)

Written by hand (Claude, Opus 5.5); no third-party review.  Design: `plan/A12f_design.md` §15.4.4, §17, §20.
**No Mathlib**.  `NearS.lean` and `NearS2.lean` are not changed.

`nearRunS2` needs the weights of a W group to be natural numbers with gradZero exactly `0`.  For dodindod and
icoinico the exact weights `w*` are elements of `L`, not rationals.  Here the Bool leaf uses natural numbers
`c̄_k` with `|w_k − c̄_k| ≤ η` (`w_k` the exact real weights, shown on the `K` side) and pays for the difference
in the threshold:

* `thr2Phi = D⁹ · N₂U(F) + D⁸ · Sm · N₂U(G)`: `Kb D⁹ |Φ(p* + v) − Φ(p*) − lin Φ(v)| ≤ ρ² · thr2Phi` (Lf6 (d)).
* `leafOkWe`: the leaf `leafOkW` with the threshold `Σ c̄_k T^Φ_k + η · Σ_k thr2Phi_k`.
  The `η` term is **not** multiplied by the weights.
* `leaf ws` (first order) is unchanged: weak duality holds for any positive weights, so a first-order leaf may
  use the natural numbers as they are.
-/

namespace PackLean.A12.NearS

open PackLean.D28 (FE fzero fone fsmul Mono Poly padd psum psmulZ nth QF loHi)
open PackLean.D16 (Prob Cand LBox candPolys rotPoly faceSub shiftLb3 faceList candOk)

/-- `T2`: the bound of the second-order remainder of `Φ = F − S₀ G` at `p*`, in the scale `Kb · D⁹`, per `ρ²`. -/
def thr2Phi (sqb : List (Int × Int)) (X : SC) (F G : Poly) : Int :=
  X.D ^ 9 * n2U sqb F + X.D ^ 8 * smaxN X * n2U sqb G

/-- The table of `T2`, one entry per candidate (computed by Lean, not passed in). -/
def t2S (P : Prob) (X : SC) (cands : List Cand) : List Int :=
  cands.map (fun c => thr2Phi P.sqb X (F0S P c) (GS P c))

/-- `Σ_k T2_k` over the entries of a weight list (without the weights). -/
def wT2 (ws : List (Nat × Nat)) (t2 : List Int) : Int := (ws.map (fun (x : Nat × Nat) => nth t2 x.1 0)).sum

/-- A second-order leaf with the approximate weights `ws` of a W group and the error `eta`. -/
def leafOkWe (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List Int) (eta : Int)
    (b : LBox) (ws : List (Nat × Nat)) : Bool :=
  leafOkA P X ez cf b ws && cw.length == cf.length &&
    lbGe P X (wsum2 ws cw) b (wthr ws cf + eta * wT2 ws t2)

/-- With `eta = 0` the leaf is `leafOkW` of `nearRunS2` (the octinoct leaves). -/
theorem leafOkWe_zero (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List Int)
    (b : LBox) (ws : List (Nat × Nat)) :
    leafOkWe P X ez cf cw t2 0 b ws = leafOkW P X ez cf cw b ws := by
  simp [leafOkWe, leafOkW]

def sstep3 (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List Int) (eta : Int)
    (Wl : List (List (Nat × Nat))) (s : SState) (t : STok2) : SState :=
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
                      leafOkWe P X ez cf cw t2 eta b (nth Wl j []) }

/-- One face with the tables `cf`, `cw`, `t2` as arguments (literal tables in a check). -/
def faceOkS3 (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List Int) (eta : Int)
    (Wl : List (List (Nat × Nat))) (toks : List STok2) : Bool :=
  (toks.foldl (sstep3 P X ez cf cw t2 eta Wl) ⟨[rootS X], true⟩).ok &&
    (toks.foldl (sstep3 P X ez cf cw t2 eta Wl) ⟨[rootS X], true⟩).stack.isEmpty

/-- **The near region with second-order leaves and approximate weights.** -/
def nearRunS3 (P : Prob) (X : SC) (cands : List Cand) (ez : List Bool) (Wl : List (List (Nat × Nat))) (eta : Int)
    (faces : List (List STok2)) : Bool :=
  headS2 P X cands Wl && faces.length == 6 &&
  (List.zip faceList faces).all (fun x =>
    faceOkS3 P X ez (cfS P X cands x.1.1 x.1.2) (cfS2 P X cands x.1.1 x.1.2) (t2S P X cands) eta Wl x.2)

theorem nearRunS3_of {P : Prob} {X : SC} {cands : List Cand} {ez : List Bool} {Wl : List (List (Nat × Nat))}
    {eta : Int} {t0 t1 t2 t3 t4 t5 : List STok2}
    (hh : headS2 P X cands Wl = true)
    (f0 : faceOkS3 P X ez (cfS P X cands 0 1) (cfS2 P X cands 0 1) (t2S P X cands) eta Wl t0 = true)
    (f1 : faceOkS3 P X ez (cfS P X cands 0 (-1)) (cfS2 P X cands 0 (-1)) (t2S P X cands) eta Wl t1 = true)
    (f2 : faceOkS3 P X ez (cfS P X cands 1 1) (cfS2 P X cands 1 1) (t2S P X cands) eta Wl t2 = true)
    (f3 : faceOkS3 P X ez (cfS P X cands 1 (-1)) (cfS2 P X cands 1 (-1)) (t2S P X cands) eta Wl t3 = true)
    (f4 : faceOkS3 P X ez (cfS P X cands 2 1) (cfS2 P X cands 2 1) (t2S P X cands) eta Wl t4 = true)
    (f5 : faceOkS3 P X ez (cfS P X cands 2 (-1)) (cfS2 P X cands 2 (-1)) (t2S P X cands) eta Wl t5 = true) :
    nearRunS3 P X cands ez Wl eta [t0, t1, t2, t3, t4, t5] = true := by
  simp only [nearRunS3, hh, faceList, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    f0, f1, f2, f3, f4, f5, Bool.and_true, Bool.true_and, List.length_cons, List.length_nil]
  rfl

/-! ## Segments (as `NearS2`): key = the stack -/

open PackLean.Formal.KSeg

theorem s3StepMono (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List Int)
    (eta : Int) (Wl : List (List (Nat × Nat))) : StepMono (sstep3 P X ez cf cw t2 eta Wl) sOk := by
  intro s t h
  unfold sOk sstep3 at *
  split at h
  · simp at h
  · split at h <;> simp_all

theorem s3StepKeyed (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List Int)
    (eta : Int) (Wl : List (List (Nat × Nat))) : StepKeyed (sstep3 P X ez cf cw t2 eta Wl) sOk sKey := by
  intro s s' t h h' hk
  cases s; cases s'
  simp only [sOk, sKey] at h h' hk
  subst h h' hk
  exact ⟨rfl, rfl⟩

def segChkS3 (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List Int) (eta : Int)
    (Wl : List (List (Nat × Nat))) (k : List LBox) (ts : List STok2) (k' : List LBox) : Bool :=
  let s := ts.foldl (sstep3 P X ez cf cw t2 eta Wl) (sInit k)
  s.ok && decide (sKey s = k')

theorem segOkS3_of {P : Prob} {X : SC} {ez : List Bool} {cf : List Item} {cw : List Poly} {t2 : List Int}
    {eta : Int} {Wl : List (List (Nat × Nat))} {k : List LBox} {ts : List STok2} {k' : List LBox}
    (h : segChkS3 P X ez cf cw t2 eta Wl k ts k' = true) :
    SegOk (sstep3 P X ez cf cw t2 eta Wl) sOk sKey sInit k ts k' := by
  unfold segChkS3 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem segS3_append {P : Prob} {X : SC} {ez : List Bool} {cf : List Item} {cw : List Poly} {t2 : List Int}
    {eta : Int} {Wl : List (List (Nat × Nat))} {a b c : List LBox} {t1 t2' : List STok2}
    (h1 : SegOk (sstep3 P X ez cf cw t2 eta Wl) sOk sKey sInit a t1 b)
    (h2 : SegOk (sstep3 P X ez cf cw t2 eta Wl) sOk sKey sInit b t2' c) :
    SegOk (sstep3 P X ez cf cw t2 eta Wl) sOk sKey sInit a (t1 ++ t2') c :=
  SegOk.append (s3StepMono P X ez cf cw t2 eta Wl) (s3StepKeyed P X ez cf cw t2 eta Wl) sInitOk h1 h2

theorem faceOkS3_of {P : Prob} {X : SC} {ez : List Bool} {cf : List Item} {cw : List Poly} {t2 : List Int}
    {eta : Int} {Wl : List (List (Nat × Nat))} {ts : List STok2}
    (h : SegOk (sstep3 P X ez cf cw t2 eta Wl) sOk sKey sInit [rootS X] ts []) :
    faceOkS3 P X ez cf cw t2 eta Wl ts = true := by
  obtain ⟨h1, h2⟩ := h
  unfold sInit sOk at h1
  unfold sInit sKey at h2
  unfold faceOkS3
  simp [h1, h2]

end PackLean.A12.NearS
