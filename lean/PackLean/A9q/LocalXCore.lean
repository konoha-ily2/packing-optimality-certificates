import PackLean.A9q.KData
import PackLean.D45DT.Core

/-!
# A9q stage 4: the local lemma of way X (dodintet_n02, the equality s* = s₀), the Bool side

Design: `plan/A9q_dodintet_eq_design.md` §3.2, §9.  The Python original is `pp/global_opt/d45x_dodintet_local.py`
(way X of `pp/global_opt/NOTES_dodintet.md` §10).  This file is the computation only; the meaning is proved elsewhere.

The coefficient field is K = ℚ(√5)(√c₁)(√c₃) (`A9q.Tower`).  A tower integer `T` is stored as an `FE` of length 8
(`ofT`, order `a.a.a, a.a.b, a.b.a, a.b.b, b.a.a, …`, i.e. the basis `φ^i √c₁^j √c₃^k` at index `4k + 2j + i`).
All the linear operations of `PackLean.D28` on polynomials (`padd`, `psum`, `psmulZ`, `pmulAff`, `loHi`) work on such
coefficients unchanged; only the product (`tm`, by `T.mul`) and the sign (`tsg`, by `T.sgn`) are new.

Differences from way Y (`PackLean.D45DT.locParts` … `tubeRun`):
* the base point `p0` and direction `d` of a tube and the centre quaternion `q` are in K (scaled to tower integers),
  the side direction `w` is rational (scaled to integers);
* `c̄` and `k̂` are replaced by the exact `c₀` and `k` of `A9q.KData` (common denominator `Dc`);
* `e₀ ≥ 0` at both ends of `u` is decided exactly by `tsg`;
* the lower bound of Λ uses the same expansion as way Y with the 8 basis values bracketed at `2^sqk`
  (`sqb`, checked by `sqbOkX`).
-/

namespace PackLean.A9q.LocalX

open PackLean.D28 (FE Mono Poly padd psum psmulZ pmulAff incAt nth fadd fneg fsmul fIsZero loHi monoLb)
open PackLean.D45DT (BV BTOP dval Rat2 LB lsplitT LS toD lroots)
open PackLean.A9q.Tower PackLean.A9q.KData

/-! ## tower integers as `FE` of length 8 -/

def toT (a : FE) : T :=
  ⟨⟨⟨nth a 0 0, nth a 1 0⟩, ⟨nth a 2 0, nth a 3 0⟩⟩, ⟨⟨nth a 4 0, nth a 5 0⟩, ⟨nth a 6 0, nth a 7 0⟩⟩⟩

def ofT (x : T) : FE := [x.a.a.a, x.a.a.b, x.a.b.a, x.a.b.b, x.b.a.a, x.b.a.b, x.b.b.a, x.b.b.b]

def tm (a b : FE) : FE := ofT (T.mul (toT a) (toT b))
def tsg (a : FE) : Int := (toT a).sgn
def tz : FE := [0, 0, 0, 0, 0, 0, 0, 0]
def tI (c : Int) : FE := [c, 0, 0, 0, 0, 0, 0, 0]
/-- the basis element of index `i` (`φ^i₀ √c₁^i₁ √c₃^i₂`) -/
def tE (i : Nat) : FE := (List.range 8).map (fun j => if j == i then 1 else 0)

/-! ## polynomials in (u, w, p1, p2, p3) with tower coefficients -/

def M5 : Mono := [0, 0, 0, 0, 0]
def pI (c : Int) : Poly := if c == 0 then [] else [(M5, tI c)]
def pF (c : FE) : Poly := if fIsZero c then [] else [(M5, c)]
def pV (i : Nat) (c : FE) : Poly := if fIsZero c then [] else [(incAt M5 i, c)]
def pM (p q : Poly) : Poly :=
  psum (p.map (fun (m, a) => q.map (fun (n, b) => (List.zipWith (· + ·) m n, tm a b))))
def pS (p q : Poly) : Poly := padd p (psmulZ (-1) q)
def pSum (l : List Poly) : Poly := psum l
def psmulT (c : FE) (p : Poly) : Poly := p.map (fun (m, a) => (m, tm c a))

/-! ## the data -/

/-- one tube of way X (all lists of `FE` are tower integers, length 8) -/
structure TubeX where
  side : Nat            -- 0 = A (κ_A), 1 = B (κ_B)
  ulo : Rat2
  uhi : Rat2
  r0 : Rat2
  dl : Nat              -- common denominator of p0, d (tower) and w (rational)
  p0 : List FE
  d : List FE
  w : List Int
  q : List FE           -- a positive multiple of the centre quaternion q_c
  deriving Inhabited

structure PrmX where
  dv : Nat                    -- vertices times dv are tower integers
  verts : List (List FE)
  sqb : List (Int × Int)      -- the 8 basis values times 2^sqk, bracketed
  sqk : Nat
  tA : TubeX
  tB : TubeX
  deriving Inhabited

def nthK (xs : List KQ) (i : Nat) : KQ := xs.getD i ⟨T.ofInt 0, 1⟩

/-- the common denominator of `c₀` and `k` -/
def Dc : Nat := (nthK c0 0).den
def c0n : FE := ofT (nthK c0 0).num
def kn (i : Nat) : FE := ofT (nthK k i).num

/-- κ of the side (0 = A, 1 = B) as a linear form in the n coordinates (x, y, 1), over `Dc`.
  B: κ_B(p) = k·p; A: κ_A(p) = −k·σp, σ = diag(1, −1, 1). -/
def kapX (side : Nat) : List FE :=
  if side == 1 then [kn 0, kn 1, kn 2] else [fneg (kn 0), kn 1, fneg (kn 2)]

/-- the constants agree: one denominator for `c₀` and `k`, all positive -/
def constsOkX : Bool :=
  decide (0 < Dc) && (nthK k 0).den == Dc && (nthK k 1).den == Dc && (nthK k 2).den == Dc && k.length == 3

/-- the bracket: `lo ≤ 2^sqk·β_i ≤ hi` for the 8 basis values, decided exactly in the tower -/
def sqbOkX (P : PrmX) : Bool :=
  P.sqb.length == 8 &&
  (List.range 8).all (fun i =>
    let lh := nth P.sqb i (0, 0)
    decide (tsg (fadd (fsmul ((2 : Int) ^ P.sqk) (tE i)) (fneg (tI lh.1))) ≥ 0) &&
    decide (tsg (fadd (tI lh.2) (fneg (fsmul ((2 : Int) ^ P.sqk) (tE i)))) ≥ 0))

/-! ## the candidate polynomials -/

structure LocPartsX where
  nterm : List Poly
  bterm : List (List Poly)
  sub : Poly

/-- P̃ = S·|q|²·F_c, S = 4·Dc·dl·dv·(scale of q)²; as in `D45DT.locParts` with c̄, k̂ replaced by c₀, k. -/
def locPartsX (P : PrmX) (t : TubeX) : LocPartsX :=
  let kap := kapX t.side
  let nI : List Poly := [padd (padd (pF (nth t.p0 0 tz)) (pV 0 (nth t.d 0 tz))) (pV 1 (tI (nth t.w 0 0))),
                         padd (padd (pF (nth t.p0 1 tz)) (pV 0 (nth t.d 1 tz))) (pV 1 (tI (nth t.w 1 0))),
                         pI t.dl]
  let qc : List Poly := t.q.map pF
  let one : Poly := pI 1
  let pq : List Poly := [one, pV 2 (tI 1), pV 3 (tI 1), pV 4 (tI 1)]
  let w1 := nth qc 0 []; let x1 := nth qc 1 []; let y1 := nth qc 2 []; let z1 := nth qc 3 []
  let w2 := nth pq 0 []; let x2 := nth pq 1 []; let y2 := nth pq 2 []; let z2 := nth pq 3 []
  let w := pS (pS (pS (pM w1 w2) (pM x1 x2)) (pM y1 y2)) (pM z1 z2)
  let a := pS (padd (padd (pM w1 x2) (pM x1 w2)) (pM y1 z2)) (pM z1 y2)
  let b := padd (padd (pS (pM w1 y2) (pM x1 z2)) (pM y1 w2)) (pM z1 x2)
  let c := padd (pS (padd (pM w1 z2) (pM x1 y2)) (pM y1 x2)) (pM z1 w2)
  let two (p : Poly) : Poly := psmulZ 2 p
  let ww := pM w w; let aa := pM a a; let bb := pM b b; let cc := pM c c
  let M : List Poly :=
    [pS (pS (padd ww aa) bb) cc, two (pS (pM a b) (pM w c)), two (padd (pM a c) (pM w b)),
     two (padd (pM a b) (pM w c)), pS (padd (pS ww aa) bb) cc, two (pS (pM b c) (pM w a)),
     two (pS (pM a c) (pM w b)), two (padd (pM b c) (pM w a)), pS (pS (padd ww cc) aa) bb]
  let Nq := padd (padd ww aa) (padd bb cc)
  let X (v : Nat) : List Poly := (List.range 3).map (fun i =>
    pSum ((List.range 3).map (fun j => psmulT ((nth P.verts v []).getD j tz) (nth M (3 * i + j) []))))
  let nv := P.verts.length
  let Xs := (List.range nv).map X
  let L : Int := (Dc : Int)
  let bt := nth BV BTOP []
  { nterm := Xs.map (fun Xv => psmulZ (4 * L) (pSum ((List.range 3).map (fun i => pM (nth nI i []) (nth Xv i [])))))
    bterm := (List.range 4).map (fun f =>
      let bf := nth BV f []
      let wts := pSum ((List.range 3).map (fun i => psmulZ (nth bt i 0 - nth bf i 0) (nth nI i [])))
      Xs.map (fun Xv => psmulZ L (pM wts (pSum ((List.range 3).map (fun i => psmulZ (nth bf i 0) (nth Xv i [])))))))
    sub := psmulZ (4 * (P.dv : Int))
      (pM (padd (psmulT c0n (pSum ((List.range 3).map (fun i => psmulZ (nth bt i 0) (nth nI i [])))))
                (pSum ((List.range 3).map (fun i => psmulT (nth kap i tz) (nth nI i [])))))
          Nq) }

def candPolyX (L : LocPartsX) (cd : List Nat) : Poly :=
  let top := nth cd 0 0
  pS (padd (nth L.nterm top [])
    (pSum ([(0, 1), (1, 2), (3, 3)].map (fun (fj : Nat × Nat) => nth (nth L.bterm fj.1 []) (nth cd fj.2 0) []))))
    L.sub

/-- split into e0 = e00 + e01·u (degree 0 in ζ = (w, p)) and Λ in (u, r, ζ̂_w, ζ̂_1, ζ̂_2, ζ̂_3) -/
def splitE0X (p : Poly) : Option (FE × FE × Poly) :=
  let e0ok := p.all (fun (m, _) => nth m 1 0 + nth m 2 0 + nth m 3 0 + nth m 4 0 != 0 || nth m 0 0 ≤ 1)
  if !e0ok then none else
  let e00 := p.foldl (fun acc (m, a) => if m == [0, 0, 0, 0, 0] then fadd acc a else acc) tz
  let e01 := p.foldl (fun acc (m, a) => if m == [1, 0, 0, 0, 0] then fadd acc a else acc) tz
  let lam := psum (p.filterMap (fun (m, a) =>
    let z := nth m 1 0 + nth m 2 0 + nth m 3 0 + nth m 4 0
    if z == 0 then none else some [([nth m 0 0, z - 1, nth m 1 0, nth m 2 0, nth m 3 0, nth m 4 0], a)]))
  some (e00, e01, lam)

/-- D^dmax·Λ(centre + W t / D) on [−1, 1]^6, lower bound (as `D45DT.lamLb`, the basis bracketed by `sqb`) -/
def lamLbX (sqb : List (Int × Int)) (D : Int) (dmax : Nat) (H : Poly) (lo hi : List Int) : Option Int :=
  let Cc := List.zipWith (fun l h => (l + h) / 2) lo hi
  let W := List.zipWith (fun l h => (h - l) / 2) lo hi
  if H.any (fun (m, _) => decide (m.foldl (· + ·) 0 > dmax)) then none else
  let S := psum (H.map (fun (m, a) =>
    let tot := m.foldl (· + ·) 0
    let base : Poly := [([0, 0, 0, 0, 0, 0], fsmul (D ^ (dmax - tot)) a)]
    (List.zip (List.range 6) m).foldl (fun acc (x : Nat × Nat) =>
      (List.range x.2).foldl (fun acc2 _ =>
        let c := nth Cc x.1 0; let w := nth W x.1 0
        if w == 0 then psmulZ c acc2 else pmulAff acc2 c w x.1) acc) base))
  some (S.foldl (fun acc (m, a) =>
    let kind := if m.all (· == 0) then 0 else if m.all (· % 2 == 0) then 1 else 2
    acc + monoLb kind (loHi sqb a)) 0)

structure LCtxX where
  D : Int
  U : List Int
  cands : List (FE × FE × Poly)

def lleafX (P : PrmX) (c : LCtxX) (s : LS) (ci : Nat) : LS :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    let wf := (List.zipWith (fun l h => decide (l ≤ h) && (h - l) % 2 == 0) b.lo b.hi).all id
    let (e00, e01, lam) := nth c.cands ci (tz, tz, [])
    let e0at (u : Int) : Bool := decide (tsg (fadd (fsmul c.D e00) (fsmul u e01)) ≥ 0)
    let lamOk := match lamLbX P.sqb c.D 6 lam b.lo b.hi with
      | some v => decide (v > 0)
      | none => false
    { s with stack := rest, nAcc := s.nAcc + 1,
             ok := s.ok && wf && decide (ci < c.cands.length) && e0at (nth b.lo 0 0) && e0at (nth b.hi 0 0) && lamOk }

def lcharX (P : PrmX) (c : LCtxX) (s : LS) (ch : Char) : LS :=
  if s.pend then
    match dval ch with
    | none => { s with ok := false }
    | some v => lleafX P c { s with pend := false } v
  else if ch == '.' then
    match s.stack with
    | [] => { s with ok := false }
    | b :: rest =>
      match lsplitT c.U b with
      | none => { s with ok := false }
      | some (b1, b2) => { s with stack := b1 :: b2 :: rest }
  else if ch == 'a' then { s with pend := true }
  else { s with ok := false }

/-- the candidates of a tube, split (`none` if a candidate does not split) -/
def tubeCands (P : PrmX) (t : TubeX) (cands : List (List Nat)) : Option (List (FE × FE × Poly)) :=
  let L := locPartsX P t
  let sp := cands.map (fun cd => splitE0X (candPolyX L cd))
  if sp.all Option.isSome && cands.all (fun cd => cd.length == 4 && cd.all (· < P.verts.length))
  then some (sp.map (fun o => o.getD (tz, tz, []))) else none

/-- one root face `fi` (0..7) of a tube: (ok, leaves); the tokens as a `List Char` (the kernel does not reduce
  `String` well) -/
def faceRunX (P : PrmX) (t : TubeX) (cs : List (FE × FE × Poly)) (D : Int) (fi : Nat) (toks : List Char) :
    Bool × Nat :=
  match toD D t.ulo, toD D t.uhi, toD D t.r0 with
  | some ulo, some uhi, some r0 =>
    let U : List Int := [uhi - ulo, r0, 2 * D, 2 * D, 2 * D, 2 * D]
    let root := nth (lroots D ulo uhi r0) fi ⟨[], []⟩
    let ctx : LCtxX := ⟨D, U, cs⟩
    let s := toks.foldl (lcharX P ctx) ⟨[root], true, 0, false⟩
    (decide (ulo < uhi) && decide (0 < r0) && decide (fi < 8) && s.ok && s.stack.isEmpty && !s.pend, s.nAcc)
  | _, _, _ => (false, 0)

/-! ## The form with the coefficients of Λ rounded once (mid point and radius)

`loHi sqb a = (l, h)` brackets `2^sqk · tv a`; the mid polynomial has the integer coefficients `l + h` (an `FE` of
length 1) and the radius list `h − l ≥ 0`, so `2^(sqk+1) · Λ = M + E` with `|E| ≤ Σ rᵢ |monoᵢ|`.  At a leaf the
lower bound of `D^6 · M(z / D)` is `lamLbX [(1, 1)]` (one component, `√1 = 1`) and the radius part is bounded by
`Σ rᵢ D^(6 − deg) Π Bₖ^eₖ`, `Bₖ = max(|loₖ|, |hiₖ|)`.  The leaf is accepted if the difference is positive.
-/

def midRad (sqb : List (Int × Int)) (lam : Poly) : Poly × List (Mono × Int) :=
  (lam.map (fun (m, a) => let lh := loHi sqb a; (m, [lh.1 + lh.2])),
   lam.map (fun (m, a) => let lh := loHi sqb a; (m, lh.2 - lh.1)))

def radUb (D : Int) (dmax : Nat) (R : List (Mono × Int)) (lo hi : List Int) : Int :=
  let B := List.zipWith (fun l h => (max l.natAbs h.natAbs : Int)) lo hi
  R.foldl (fun acc (m, r) =>
    acc + r * D ^ (dmax - m.foldl (· + ·) 0) * (List.zip B m).foldl (fun p (x : Int × Nat) => p * x.1 ^ x.2) 1) 0

structure LCtxM where
  D : Int
  U : List Int
  cands : List (FE × FE × Poly × List (Mono × Int))

def lleafM (c : LCtxM) (s : LS) (ci : Nat) : LS :=
  match s.stack with
  | [] => { s with ok := false }
  | b :: rest =>
    let wf := (List.zipWith (fun l h => decide (l ≤ h) && (h - l) % 2 == 0) b.lo b.hi).all id
    let (e00, e01, mid, rad) := nth c.cands ci (tz, tz, [], [])
    let e0at (u : Int) : Bool := decide (tsg (fadd (fsmul c.D e00) (fsmul u e01)) ≥ 0)
    let lamOk := match lamLbX [(1, 1)] c.D 6 mid b.lo b.hi with
      | some v => decide (v - radUb c.D 6 rad b.lo b.hi > 0)
      | none => false
    { s with stack := rest, nAcc := s.nAcc + 1,
             ok := s.ok && wf && decide (ci < c.cands.length) && e0at (nth b.lo 0 0) && e0at (nth b.hi 0 0) && lamOk }

def lcharM (c : LCtxM) (s : LS) (ch : Char) : LS :=
  if s.pend then
    match dval ch with
    | none => { s with ok := false }
    | some v => lleafM c { s with pend := false } v
  else if ch == '.' then
    match s.stack with
    | [] => { s with ok := false }
    | b :: rest =>
      match lsplitT c.U b with
      | none => { s with ok := false }
      | some (b1, b2) => { s with stack := b1 :: b2 :: rest }
  else if ch == 'a' then { s with pend := true }
  else { s with ok := false }

def candsM (P : PrmX) (cs : List (FE × FE × Poly)) : List (FE × FE × Poly × List (Mono × Int)) :=
  cs.map (fun (e00, e01, lam) => let mr := midRad P.sqb lam; (e00, e01, mr.1, mr.2))

def faceRunM (P : PrmX) (t : TubeX) (cs : List (FE × FE × Poly)) (D : Int) (fi : Nat) (toks : List Char) :
    Bool × Nat :=
  match toD D t.ulo, toD D t.uhi, toD D t.r0 with
  | some ulo, some uhi, some r0 =>
    let U : List Int := [uhi - ulo, r0, 2 * D, 2 * D, 2 * D, 2 * D]
    let root := nth (lroots D ulo uhi r0) fi ⟨[], []⟩
    let ctx : LCtxM := ⟨D, U, candsM P cs⟩
    let s := toks.foldl (lcharM ctx) ⟨[root], true, 0, false⟩
    (decide (ulo < uhi) && decide (0 < r0) && decide (fi < 8) && s.ok && s.stack.isEmpty && !s.pend, s.nAcc)
  | _, _, _ => (false, 0)

/-- a whole tube (8 root faces in the Python order) -/
def tubeRunX (P : PrmX) (t : TubeX) (cands : List (List Nat)) (D : Int) (faces : List (List Char)) :
    Bool × List Nat :=
  match tubeCands P t cands with
  | none => (false, [])
  | some cs =>
    let res := (List.range faces.length).map (fun fi => faceRunX P t cs D fi (nth faces fi []))
    (faces.length == 8 && res.all (·.1), res.map (·.2))

end PackLean.A9q.LocalX
