import PackLean.A15.GCore
import PackLean.A15.ConstsData


/-!
# A15 stage 1: parts of the local-region check (Bool, no Mathlib) -- exact polynomial `locPX` and check of the substitute items `surOk`

Design notes §4.2, §7 (`plan/A15_design.md`, authors' working notes).

* `locPX`: a copy of `D40.locP` with the integer constants (s̄, κ, centre) replaced by polynomials in g; a polynomial in the 6 variables (h, k′, p₁, p₂, p₃, g).
  The overall positive constant factor is 8·SD·KDX·Dc² (Dc is the lcm of the denominators of the centre components). s₀ = Ŝ(g)/SD,
  κ̃ = (6·A0UP + 4·A1UP·h − 25·2571·k′)/KDX (KDX = 82272 = lcm(13712, 20568, 32)); side A uses −κ̃ (same sign as `D40.locP`).
* `coefAt p m`: coefficient of the 5-variable monomial m (a polynomial `UP` in g).
* One row `(m, mid, rad, w)` of the substitute items (`SEnt`):
  m of ζ-degree ≥ 1: mid ≤ 2^e·a_m(gX) ≤ mid + rad (at both ends of `gIv`).
  m of ζ-degree 0: (Z) mid = 0 and a_m = Q5·w (cofactor), or (P) rad = 0 and mid ≤ 2^e·a_m(gX) (lower bound only).
* `surOk tube e ents p`: the monomials are distinct and of length 5, every monomial of a term of p is in the table, and each row satisfies the above.
* `itemOf tube ents`: the item (e₀′, Λ′) passed to the current checker (`D40.lstep`): Pmid = Σ mid·x^m is split by `splitP`,
  and E = Σ_{ζ-degree ≥ 1} rad is subtracted from the constant term of Λ′.
-/

namespace PackLean.A15

open PackLean.D40 (Poly Mono padd psmul psub psum pmul nth bvec vt vsub mv2 dotIP dotPP rotP Cand
  decCand zdeg splitP)
open PackLean.A12 PackLean.A15.ConstsData

/-! ## Polynomials in g as 6-variable polynomials -/

/-- g^i·c (6 variables). -/
def gmono (i : Nat) (c : Int) : Poly := if c == 0 then [] else [([0, 0, 0, 0, 0, i], c)]

/-- a(g) as a 6-variable polynomial. -/
def gpoly (a : UP) : Poly := psum ((List.range a.length).map fun i => gmono i (a.getD i 0))

/-- Product of quaternions with polynomial entries. -/
def qmulPP (p q : List Poly) : List Poly :=
  match p, q with
  | [w1, x1, y1, z1], [w2, x2, y2, z2] =>
    [psum [pmul w1 w2, psmul (-1) (pmul x1 x2), psmul (-1) (pmul y1 y2), psmul (-1) (pmul z1 z2)],
     psum [pmul w1 x2, pmul x1 w2, pmul y1 z2, psmul (-1) (pmul z1 y2)],
     psum [pmul w1 y2, psmul (-1) (pmul x1 z2), pmul y1 w2, pmul z1 x2],
     psum [pmul w1 z2, pmul x1 y2, psmul (-1) (pmul y1 x2), pmul z1 w2]]
  | _, _ => []

/-- Dc, the lcm of the denominators of the components of centre i. -/
def cenDen (i : Nat) : Int :=
  ((cens.getD i []).map (·.2)).foldl (fun a d => (Int.lcm a d : Int)) 1

/-- Numerators of the quaternion of centre i (denominator Dc, polynomials in g). -/
def cenQ (i : Nat) : List Poly :=
  (cens.getD i []).map fun x => gpoly (upSmul (cenDen i / x.2) x.1)

/-- M(q) and |q|² for q = q_c ⊗ (1, p₁, p₂, p₃) (times Dc²). -/
def centerMQX (i : Nat) : List Poly × Poly :=
  rotP (qmulPP (cenQ i) [pconst6 1, pvar6 2, pvar6 3, pvar6 4])

/-- n of a side (6 variables). -/
def nPoly6 (side : Nat) : List Poly :=
  let h := pvar6 0; let k := pvar6 1; let one := pconst6 1
  if side == 0 then [psub one h, psub (psub one h) k, one]
  else [psub one h, padd (padd (pconst6 (-1)) h) k, one]

def KDX : Int := 82272

/-- κ̃·KDX = 6·A0UP + 4·A1UP·h − 25·2571·k′. -/
def kapPX : Poly :=
  padd (gpoly (upSmul 6 A0UP)) (padd (pmul (gpoly (upSmul 4 A1UP)) (pvar6 0)) (psmul (-25 * 2571) (pvar6 1)))

/-- **Exact candidate polynomial** (copy of `D40.locP`, times 8·SD·KDX, with S times 2·SD, and further times Dc²). -/
def locPX (side : Nat) (MQ : List Poly × Poly) (c : Cand) : Poly :=
  let S := gpoly SUP; let sd := SD; let KD := KDX
  let M := MQ.1; let Q := MQ.2
  if c.typ == 2 then
    psub (psmul sd (psum ((List.range 4).map (fun f => dotIP (nth bvec f []) (mv2 M (nth c.vs f 0))))))
         (pmul (psmul 4 S) Q)
  else
    let n := nPoly6 side
    let mue := c.mu
    let b2 := nth bvec 2 []
    let nI (w : List Int) : Poly := psum (List.zipWith (fun x y => psmul x y) w n)
    let t0 := psmul (4 * sd * KD) (dotPP n (mv2 M c.top))
    let tf := psum ((List.range 4).map (fun f =>
      let bf := nth bvec f []
      pmul (padd (nI (vsub b2 bf)) (pconst6 mue)) (psmul (sd * KD) (dotIP bf (mv2 M (nth c.vs f 0))))))
    let sq := pmul (psmul (4 * KD) S) (padd (nI b2) (pconst6 mue))
    let sg : Int := if side == 0 then -1 else 1
    psum [t0, tf, psmul (-1) (pmul sq Q), psmul (sg * 8 * sd) (pmul kapPX Q)]

/-! ## Coefficients per monomial and substitute items -/

/-- c·g^j (`UP`). -/
def upMono (j : Nat) (c : Int) : UP := List.replicate j 0 ++ [c]

/-- Coefficient of the 5-variable monomial m (a polynomial in g). -/
def coefAt (p : Poly) (m : Mono) : UP :=
  p.foldl (fun acc x => if x.1.take 5 == m then upAdd acc (upMono (nth x.1 5 0) x.2) else acc) []

/-- One row of the substitute items: (monomial, mid, rad, cofactor). -/
abbrev SEnt := Mono × Int × Int × UP

/-- Check of one row (a = a_m, scale 2^e). -/
def entOk (tube : Bool) (e : Nat) (x : SEnt) (a : UP) : Bool :=
  let mid := x.2.1; let rad := x.2.2.1; let w := x.2.2.2
  let iv := gIv a; let D := gD ^ a.length
  if zdeg tube x.1 == 0 then
    (mid == 0 && cofOk a w) || (rad == 0 && decide (mid * D ≤ iv.1 * 2 ^ e))
  else
    decide (0 ≤ rad) && decide (mid * D ≤ iv.1 * 2 ^ e) && decide (iv.2 * 2 ^ e ≤ (mid + rad) * D)

/-- **Check of the substitute items** (Bool side of N3). -/
def surOk (tube : Bool) (e : Nat) (ents : List SEnt) (p : Poly) : Bool :=
  let ms := ents.map (·.1)
  ms.eraseDups.length == ms.length && ms.all (·.length == 5) &&
  p.all (fun x => x.1.length == 6 && ms.contains (x.1.take 5)) &&
  ents.all (fun x => entOk tube e x (coefAt p x.1))

/-- Item (e₀′, Λ′) passed to the current checker. -/
def itemOf (tube : Bool) (ents : List SEnt) : Poly × Poly :=
  let Pm : Poly := psum (ents.map fun x => if x.2.1 == 0 then [] else [(x.1, x.2.1)])
  let E : Int := (ents.filter (fun x => zdeg tube x.1 != 0)).foldl (fun a x => a + x.2.2.1) 0
  let sp := splitP tube Pm
  (sp.1, padd sp.2 (pconst6 (-E)))

/-- Exact polynomial for centre i and candidate code. -/
def candPX (i side code : Nat) : Poly := locPX side (centerMQX i) (decCand code)

end PackLean.A15
