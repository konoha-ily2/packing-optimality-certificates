import PackLean.D16.KernelSegR

/-!
# RD2 stage 1 (2026-11-28): far leaves with multipliers that are affine in the box coordinates (rule Ca)

Written by hand (Claude, Opus 5.5); no third-party review. Design: `plan/RD2_leaf_rules.md` 1 and 7,
Python counterpart `pp/global_opt/rd2_ca.py` (`check_ca`).

A leaf `A` of `D16.Core` carries constant multipliers λ_f (one vertex v_f per face) and μ. Here a leaf carries
terms (f, v, a) with α_fv(s) = (a₀ + a₁s₁ + a₂s₂ + a₃s₃)/qa on the box coordinates s ∈ [−1,1]³, and
μ(s) = (m₀ + Σ m_k s_k)/qa. The Boolean conditions (`ctermsOk`):

* a₀ ≥ |a₁| + |a₂| + |a₃| for every term and m₀ ≥ Σ|m_k|, so α_fv ≥ 0 and μ ≥ 0 on the whole box;
* Σ a₀ = qa and Σ a_k = 0 (k = 1, 2, 3), so Σ_f λ_f(s) = 1 at every point, λ_f := Σ_v α_fv.

For every vertex w of P_T the polynomial
  Σ_b s_b · Q_b(w)   (s₀ := 1),
  Q_b(w) = Σ a_b · n_f·Rq v + N (m_b D0 − [b = 0] qa S̄) + T (Σ a_b n_f·w) N + m_b T (Rq n0)·w
(the polynomial of `farLbW` with the constant multipliers replaced by the b-th coefficients, same scale K)
is a cubic in s, and its lower bound (`lbCubic`, the same rule as `lbQuad`: constant, even powers only when
negative, the rest −|c|) must be ≥ 0.

Meaning (not formalised here): at a fixed point of the box the multipliers are numbers with α ≥ 0, Σλ = 1,
μ ≥ 0, and the argument of `FarAccept.accept_bound` goes through with λ_f n_f·R v_f replaced by
Σ_v α_fv n_f·R v (each n_f·(R v + t) ≤ S for every vertex v of the piece).
The value of the cubic at s is K·qa times the expression that `accept_bound` bounds at that point.
-/

namespace PackLean.RD2
open PackLean.D28 (FE fadd fsub fneg fsmul fzero fofInt fmul loHi monoLb Quad RBox rboxQ rboxWf rotQ combine
  nth vecGet split3)
open PackLean.D16
open PackLean.D16.KSegR (redG redOk redBox redP)

/-- one term of the affine multipliers: face f, piece vertex v, coefficients [a₀, a₁, a₂, a₃] (denominator qa) -/
structure CTerm where
  f : Nat
  v : Nat
  a : List Int

/-- a₀ ≥ |a₁| + |a₂| + |a₃| (the affine function is ≥ 0 on [−1,1]³) -/
def linNonneg (l : List Int) : Bool :=
  match l with
  | [a0, a1, a2, a3] => decide ((a1.natAbs : Int) + a2.natAbs + a3.natAbs ≤ a0)
  | _ => false

def coefSum (ts : List CTerm) (b : Nat) : Int := ts.foldl (fun s tm => s + nth tm.a b 0) 0

def ctermsOk (P : Prob) (qa : Nat) (mu : List Int) (ts : List CTerm) : Bool :=
  ts.all (fun tm => decide (tm.f < P.normals.length) && decide (tm.v < P.verts.length) && linNonneg tm.a) &&
  linNonneg mu &&
  coefSum ts 0 == (qa : Int) && coefSum ts 1 == 0 && coefSum ts 2 == 0 && coefSum ts 3 == 0

/-- the part of Q_b that does not depend on w: Σ a_b n_f·Rq v (10 coefficients, scale a1 as in `farLbW`) -/
def caG (P : Prob) (Rq : List Quad) (ts : List CTerm) (b : Nat) : List FE :=
  let k := P.nb; let ps := P.ps
  let a1 : Int := (P.dn0 : Int) * P.dp * P.d0.den * P.sbar.2 * P.tt.2
  let coef (t : Nat) : FE :=
    let i := t / 3; let j := t % 3
    ts.foldl (fun acc (tm : CTerm) =>
      let n := nth P.normals tm.f []; let v := nth P.verts tm.v []
      fadd acc (fsmul (nth tm.a b 0 * a1) (fmul ps (vecGet n i k) (vecGet v j k)))) (fzero k)
  combine k ((List.range 9).map (fun t => (coef t, nth Rq t [])))

/-- (Rq n0)·w times dn·dv·d0d·sd (10 coefficients) -/
def caU (P : Prob) (Rq : List Quad) (w : List FE) : List FE :=
  let k := P.nb; let ps := P.ps
  combine k ((List.range 9).map (fun t =>
    (fmul ps (vecGet w (t / 3) k) (vecGet P.n0 (t % 3) k), nth Rq t [])))

/-- Q_b(w) (10 coefficients), the same scale as `farLbW` with qlam := qa -/
def caQ (P : Prob) (qa : Nat) (N : Quad) (mu : List Int) (ts : List CTerm) (G U : List FE) (w : List FE) (b : Nat) :
    List FE :=
  let k := P.nb; let ps := P.ps
  let d0d : Int := P.d0.den
  let sn := P.sbar.1; let sd : Int := P.sbar.2
  let tn := P.tt.1; let td : Int := P.tt.2
  let dn : Int := P.dn; let dv : Int := P.dv; let dn0 : Int := P.dn0; let dp : Int := P.dp
  let kD := dn * dv * dn0 * dp * sd * td
  let kS := dn * dv * dn0 * dp * d0d * td
  let kT := dv * dn0 * d0d * sd
  let kU := dn * dv * d0d * sd
  let mb : Int := nth mu b 0
  let nw : FE := ts.foldl (fun acc (tm : CTerm) =>
    fadd acc (fsmul (nth tm.a b 0) (fdot ps k (nth P.normals tm.f []) w))) (fzero k)
  let sT : Int := if b == 0 then (qa : Int) * sn * kS else 0
  let cN : FE := fadd (fsub (fsmul (mb * kD) P.d0.num) (fofInt k sT)) (fsmul (tn * kT) nw)
  List.zipWith fadd (List.zipWith fadd G (U.map (fsmul (mb * tn * kU)))) (N.map (fun r => fsmul r cN))

/-- where the monomial t of a quadratic (order [1, s1, s2, s3, s1², s1s2, s1s3, s2², s2s3, s3²]) goes after
  multiplying by s_b (b = 0: by 1). Cubic order: the 10 of the quadratic, then
  [s1³, s1²s2, s1²s3, s1s2², s1s2s3, s1s3², s2³, s2²s3, s2s3², s3³]. -/
def mulIdx : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
   [1, 4, 5, 6, 10, 11, 12, 13, 14, 15],
   [2, 5, 7, 8, 11, 13, 14, 16, 17, 18],
   [3, 6, 8, 9, 12, 14, 15, 17, 18, 19]]

/-- for each cubic monomial, the (b, t) that land on it -/
def cubSrc : List (List (Nat × Nat)) :=
  (List.range 20).map (fun j =>
    (List.range 4).foldl (fun acc b =>
      acc ++ ((List.range 10).filter (fun t => nth (nth mulIdx b []) t 0 == j)).map (fun t => (b, t))) [])

/-- kind of a cubic monomial: 0 constant, 1 only even powers (s1², s2², s3²), 2 the rest -/
def cubKind (j : Nat) : Nat := if j == 0 then 0 else if j == 4 || j == 7 || j == 9 then 1 else 2

/-- lower bound on [−1,1]³ of Σ_b s_b Q_b (the Q_b as lists of 10 field elements) -/
def lbCubic (P : Prob) (Qs : List (List FE)) (src : List (List (Nat × Nat))) : Int :=
  (List.zip (List.range 20) src).foldl (fun acc (x : Nat × List (Nat × Nat)) =>
    let c := x.2.foldl (fun a (bt : Nat × Nat) => fadd a (nth (nth Qs bt.1 []) bt.2 (fzero P.nb))) (fzero P.nb)
    acc + monoLb (cubKind x.1) (loHi P.sqb c)) 0

def caAcceptOk (P : Prob) (qa : Nat) (rb : RBox) (mu : List Int) (ts : List CTerm) : Bool :=
  ctermsOk P qa mu ts &&
  (let (Rq, N) := rotQ (rboxQ P.rden rb)
   let Gs := (List.range 4).map (caG P Rq ts)
   let src := cubSrc
   P.pv.all (fun w =>
     let U := caU P Rq w
     let Qs := (List.range 4).map (fun b => caQ P qa N mu ts (nth Gs b []) U w b)
     decide (lbCubic P Qs src ≥ 0)))

/-! ## The tree walk (same as `D16.Core.wstep` with the reduction of `KSegR.wstepR`) -/

inductive CTok where
  | split
  | D (m : Nat)
  | A (mu : List Int) (ts : List CTerm)

structure CState where
  stack : List RBox
  ok : Bool
  nA : Nat
  nD : Nat

/-- a leaf, after dividing the box and rden by g and replacing S̄ by sb (as `KSegR.leafOkR`) -/
def cleafOk (P : Prob) (qa : Nat) (sb : Int × Nat) (b : RBox) : CTok → Bool
  | .split => false
  | .D m =>
    let g := redG P.rden b
    redOk g P.rden b && rboxWf (redBox g b) && decide (m < P.pairs.length) && decide (discLb (redP P sb g) (redBox g b) m > 0)
  | .A mu ts =>
    let g := redG P.rden b
    redOk g P.rden b && rboxWf (redBox g b) && caAcceptOk (redP P sb g) qa (redBox g b) mu ts

def cstep (P : Prob) (qa : Nat) (sb : Int × Nat) (s : CState) (t : CTok) : CState :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    match t with
    | .split =>
      let (c1, c2) := split3 b
      { s with stack := c1 :: c2 :: rest,
               ok := s.ok && rboxWf b && decide (b.h0 - b.l0 > 2 ∨ b.h1 - b.l1 > 2 ∨ b.h2 - b.l2 > 2) }
    | .D _ => { s with stack := rest, ok := s.ok && rboxWf b && cleafOk P qa sb b t, nD := s.nD + 1 }
    | .A .. => { s with stack := rest, ok := s.ok && rboxWf b && cleafOk P qa sb b t, nA := s.nA + 1 }

/-- the whole far region: (every leaf passes and the 4 trees are used up, accepted, discarded) -/
def cfarRun (P : Prob) (qa : Nat) (sb : Int × Nat) (toks : List CTok) : Bool × Nat × Nat :=
  let s := toks.foldl (cstep P qa sb) ⟨rRoots P.rden, true, 0, 0⟩
  (s.ok && s.stack.isEmpty, s.nA, s.nD)

end PackLean.RD2
