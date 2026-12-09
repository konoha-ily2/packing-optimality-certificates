import PackLean.D40.FarSeg

/-!
# A15 stage 1: far-region check (Bool, no Mathlib) -- interval centres for L leaves only

Design notes §3.1, §3.2, §7 (`plan/A15_design.md`, authors' working notes). A copy of `D40.lOk`, `leafOk`, `wstep`, `nbRun`, `wsegOk`
(`D40/Core.lean` lines 249-330, `D40/FarSeg.lean`), where **in the L branch only** `D40.rInCube` (integer centre) is
replaced by `rInCubeIv` (each centre component held as an interval [qlo_j, qhi_j]/qd, tested on the bad side).
Acceptance (`farAccept`), discarded leaves (`discLb`) and the n tree (`ntreeRun`) are taken from `D40` unchanged.

The centre intervals `CI : List (List Int × List Int)` (per centre: (4 lower numerators, 4 upper numerators), denominator `P.qd`) are
an argument outside `Prm`. The side of each centre and whether it is a tube or a point are read from `P.cens` as before (`Cen.q` is not used).

`w = q̄_c ⊗ v` is linear in q_c: the coefficient of q_j in component i is component i of `qmulI (ē_j) v` (ē_0 = e_0, ē_j = −e_j).
-/

namespace PackLean.A15

open PackLean.D40

/-- ē_j (conjugated unit quaternion). -/
def ebar (j : Nat) : List Int :=
  match j with
  | 0 => [1, 0, 0, 0]
  | 1 => [0, -1, 0, 0]
  | 2 => [0, 0, -1, 0]
  | _ => [0, 0, 0, -1]

/-- Coefficient of q_j in component i of w = q̄ ⊗ v (j = 0..3). -/
def wcoef (v : List Int) (i : Nat) : List Int :=
  (List.range 4).map fun j => nth (qmulI (ebar j) v) i 0

/-- Lower end of Σ_j c_j·q_j (q_j ∈ [lo_j, hi_j]): Σ_j min(c_j·lo_j, c_j·hi_j). -/
def lbLin (c lo hi : List Int) : Int :=
  (List.range 4).foldl (fun acc j =>
    let cj := nth c j 0
    acc + min (cj * nth lo j 0) (cj * nth hi j 0)) 0

/-- Linear combination of coefficients a·c + b·d (componentwise). -/
def lin2 (a : Int) (c : List Int) (b : Int) (d : List Int) : List Int :=
  (List.range 4).map fun j => a * nth c j 0 + b * nth d j 0

/-- **Cube test at an interval centre**: for one of the signs sg, at all 8 vertices v,
  sg·w₀ > 0, and for i = 1, 2, 3, r₀.1·sg·w₀ − r₀.2·w_i ≥ 0 and r₀.1·sg·w₀ + r₀.2·w_i ≥ 0
  (each checked over the whole interval box of the centre, by the lower end of the linear form). -/
def rInCubeIv (P : Prm) (b : RBox) (lo hi : List Int) : Bool :=
  [1, -1].any (fun (sg : Int) => (rVerts P.den b).all (fun v =>
    let c0 := wcoef v 0
    decide (lbLin (lin2 sg c0 0 c0) lo hi > 0) &&
    [1, 2, 3].all (fun i =>
      decide (lbLin (lin2 (P.r0.1 * sg) c0 (-(P.r0.2 : Int)) (wcoef v i)) lo hi ≥ 0) &&
      decide (lbLin (lin2 (P.r0.1 * sg) c0 (P.r0.2 : Int) (wcoef v i)) lo hi ≥ 0))))

/-- L leaf (copy of `D40.lOk`; only the cube test uses the interval centre). -/
def lOkX (P : Prm) (CI : List (List Int × List Int)) (side : Nat) (nb : NBox) (rb : RBox) (c : Nat) :
    Bool :=
  (nInN1 P nb || nInP P nb) &&
  match P.cens[c]?, CI[c]? with
  | some ce, some iv => ce.side == side && (if ce.tube then nInN1 P nb else nInP P nb) &&
      rInCubeIv P rb iv.1 iv.2
  | _, _ => false

def leafOkX (P : Prm) (CI : List (List Int × List Int)) (side : Nat) (nb : NBox) (kN : RatI)
    (rb : RBox) : Tok → Bool
  | .split => false
  | .L c => lOkX P CI side nb rb c
  | .D m => decide (m < P.rots.length) && decide (discLb (rotQ (rboxQ P.den rb)).1 (nth P.rots m []) > 0)
  | .A code => farAccept P side nb kN (rotQ (rboxQ P.den rb)) code

def wstepX (P : Prm) (CI : List (List Int × List Int)) (side : Nat) (nb : NBox) (kN : RatI)
    (s : WState) (t : Tok) : WState :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    match t with
    | .split =>
      let cc := split3 b
      { s with stack := cc.1 :: cc.2 :: rest, ok := s.ok && rboxWf b }
    | .L _ => { s with stack := rest, ok := s.ok && rboxWf b && leafOkX P CI side nb kN b t, nL := s.nL + 1 }
    | .D _ => { s with stack := rest, ok := s.ok && rboxWf b && leafOkX P CI side nb kN b t, nD := s.nD + 1 }
    | .A _ => { s with stack := rest, ok := s.ok && rboxWf b && leafOkX P CI side nb kN b t, nA := s.nA + 1 }

/-- R tree for one n box and one side (copy of `D40.nbRun`). -/
def nbRunX (P : Prm) (CI : List (List Int × List Int)) (nb : NBox) (side : Nat) (kN : RatI)
    (toks : List Tok) : Bool × Nat × Nat × Nat :=
  let pre := nboxWf nb && decide (kN.2 > 0) && decide (side < 2) && (kN.1 == 0 || !(overlapsN1 P nb))
  let s := toks.foldl (wstepX P CI side nb kN) ⟨rRoots P.den, pre, 0, 0, 0⟩
  (s.ok && s.stack.isEmpty, s.nA, s.nD, s.nL)

/-- Segment (copy of `D40.wsegOk`). -/
def wsegOkX (P : Prm) (CI : List (List Int × List Int)) (side : Nat) (nb : NBox) (kN : RatI)
    (k0 : List RBox) (toks : List Tok) (k1 : List RBox) : Bool :=
  (toks.foldl (wstepX P CI side nb kN) (wInit k0)).ok &&
    decide ((toks.foldl (wstepX P CI side nb kN) (wInit k0)).stack = k1)

end PackLean.A15
