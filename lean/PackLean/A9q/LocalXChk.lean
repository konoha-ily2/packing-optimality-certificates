import PackLean.A9q.LocalXSeg

/-!
# A9q stage 4: the small Bool checks of the local lemma of way X (no Mathlib)

Design: `plan/A9q_dodintet_eq_design.md` §10.5.  The checks that `tubeRunM` does not do (as `tubeWfB`, `weightsOk` and
`constsOk` of way Y):
* `tubeWfX`: positive denominators, the K coordinates of the base, the direction and the centre have length 8;
* `vertsOkX`: `0 < dv` and the vertex entries have length 8; `constsLenX`: `c₀` and the κ forms have length 8;
* `weightsOkX`: at the four corners of the parallelogram, `n·dl·(b₂ − b_f) ≥ 0` for the four faces (exact, in the
  tower), so that `μ = n·b₂` is the left branch of `Low`.
-/

namespace PackLean.A9q.LocalX

open PackLean.D28 (FE fadd fsmul fneg nth)
open PackLean.D45DT (BV BTOP Rat2)

def tubeWfX (t : TubeX) : Bool :=
  decide (0 < t.ulo.2) && decide (0 < t.uhi.2) && decide (0 < t.r0.2) && decide (0 < t.dl) &&
    t.p0.all (·.length == 8) && t.d.all (·.length == 8) && t.q.all (·.length == 8)

def vertsOkX (P : PrmX) : Bool := decide (0 < P.dv) && P.verts.all (fun v => v.all (·.length == 8))

def constsLenX : Bool :=
  c0n.length == 8 && (kapX 0).all (·.length == 8) && (kapX 1).all (·.length == 8)

/-- `n·dl·u.den·w.den` at the corner `(u, w)`, coordinate `i` (tower) -/
def nWX (t : TubeX) (u w : Rat2) (i : Nat) : FE :=
  if i = 2 then tI ((t.dl : Int) * u.2 * w.2) else
  fadd (fadd (fsmul (u.2 * w.2) (nth t.p0 i tz)) (fsmul (u.1 * w.2) (nth t.d i tz))) (tI (w.1 * nth t.w i 0 * u.2))

/-- `Σ_i (b₂ − b_f)_i · nWX_i` -/
def sWX (t : TubeX) (u w : Rat2) (bf : List Int) : FE :=
  fadd (fadd (fsmul (nth (nth BV BTOP []) 0 0 - nth bf 0 0) (nWX t u w 0))
    (fsmul (nth (nth BV BTOP []) 1 0 - nth bf 1 0) (nWX t u w 1)))
    (fsmul (nth (nth BV BTOP []) 2 0 - nth bf 2 0) (nWX t u w 2))

def weightsOkX (t : TubeX) : Bool :=
  [t.ulo, t.uhi].all (fun u => [(-t.r0.1, t.r0.2), t.r0].all (fun (w : Rat2) =>
    BV.all (fun bf => decide (tsg (sWX t u w bf) ≥ 0))))

/-- all the small checks of one tube -/
def tubeChkX (P : PrmX) (t : TubeX) : Bool := tubeWfX t && weightsOkX t && vertsOkX P && constsLenX && sqbOkX P

/-! ## The rational tube of way Y (the far L leaves) inside the wide K tube -/

open PackLean.D45DT (Tube Prm)

/-- `a + b√5` (way Y, `fval PS`) as a tower integer: `√5 = 2φ − 1`. -/
def emb (a : FE) : FE := [a.getD 0 0 - a.getD 1 0, 2 * a.getD 1 0, 0, 0, 0, 0, 0, 0]

def fsub8 (a b : FE) : FE := fadd a (fneg b)

/-- the quaternion product (the order of `TetintLocalForm.qmulR`), tower entries -/
def qmT (a b : List FE) : List FE :=
  let w1 := nth a 0 tz; let x1 := nth a 1 tz; let y1 := nth a 2 tz; let z1 := nth a 3 tz
  let w2 := nth b 0 tz; let x2 := nth b 1 tz; let y2 := nth b 2 tz; let z2 := nth b 3 tz
  [fsub8 (fsub8 (fsub8 (tm w1 w2) (tm x1 x2)) (tm y1 y2)) (tm z1 z2),
   fsub8 (fadd (fadd (tm w1 x2) (tm x1 w2)) (tm y1 z2)) (tm z1 y2),
   fadd (fadd (fsub8 (tm w1 y2) (tm x1 z2)) (tm y1 w2)) (tm z1 x2),
   fadd (fsub8 (fadd (tm w1 z2) (tm x1 y2)) (tm y1 x2)) (tm z1 w2)]

/-- `q̄_K ⊗ q_Y` -/
def aQ (tK : TubeX) (tY : Tube) : List FE :=
  qmT [nth tK.q 0 tz, fneg (nth tK.q 1 tz), fneg (nth tK.q 2 tz), fneg (nth tK.q 3 tz)]
    ((List.range 4).map (fun i => emb (nth tY.q i [])))

/-- the cube: at the 8 corners `p = (±r₀, ±r₀, ±r₀)` of the cube of way Y, `w = q̄_K ⊗ q_Y ⊗ (1, p)` has `w₀ > 0`
  and `|wᵢ| ≤ r₀' w₀` (`r₀'` of the K tube) -/
def cubeOkX (tK : TubeX) (tY : Tube) : Bool :=
  let a := aQ tK tY
  let rn := tY.r0.1; let rd : Int := tY.r0.2
  decide (0 < tY.r0.2) && decide (0 < tK.r0.2) && tK.q.length == 4 &&
  [1, -1].all (fun (sx : Int) => [1, -1].all (fun (sy : Int) => [1, -1].all (fun (sz : Int) =>
    let wq := qmT a [tI rd, tI (sx * rn), tI (sy * rn), tI (sz * rn)]
    decide (tsg (nth wq 0 tz) = 1) &&
    [1, 2, 3].all (fun i =>
      decide (tsg (fsub8 (fsmul tK.r0.1 (nth wq 0 tz)) (fsmul tK.r0.2 (nth wq i tz))) ≥ 0) &&
      decide (tsg (fadd (fsmul tK.r0.1 (nth wq 0 tz)) (fsmul tK.r0.2 (nth wq i tz))) ≥ 0)))))

/-- `det` of the K tube: `d₀ w₁ − w₀ d₁` -/
def detK (tK : TubeX) : FE := fsub8 (fsmul (nth tK.w 1 0) (nth tK.d 0 tz)) (fsmul (nth tK.w 0 0) (nth tK.d 1 tz))

/-- its sign (`±1`) -/
def sdetK (tK : TubeX) : Int := if tsg (detK tK) == 1 then 1 else -1

/-- `M·(dl_K·c − p0_K)`, coordinate `i`, at the corner `(U, W)` of the tube of way Y (`M = dl_Y·U.den·W.den`) -/
def dQ (tK : TubeX) (tY : Tube) (U W : Rat2) (i : Nat) : FE :=
  fsub8 (tI ((tK.dl : Int) * (nth tY.p0 i 0 * U.2 * W.2 + U.1 * nth tY.d i 0 * W.2 + W.1 * nth tY.w i 0 * U.2)))
    (fsmul ((tY.dl : Int) * U.2 * W.2) (nth tK.p0 i tz))

/-- `M·det·u'` and `M·det·w'` (Cramer) -/
def nuQ (tK : TubeX) (tY : Tube) (U W : Rat2) : FE :=
  fsub8 (fsmul (nth tK.w 1 0) (dQ tK tY U W 0)) (fsmul (nth tK.w 0 0) (dQ tK tY U W 1))
def nwQ (tK : TubeX) (tY : Tube) (U W : Rat2) : FE :=
  fsub8 (tm (nth tK.d 0 tz) (dQ tK tY U W 1)) (tm (nth tK.d 1 tz) (dQ tK tY U W 0))

/-- `s·(N·b.den − b.num·M·det) ≥ 0`, i.e. `s·(value − b) ≥ 0` -/
def geQ (s : Int) (N : FE) (b : Rat2) (Mdet : FE) : Bool :=
  decide (tsg (fsmul s (fsub8 (fsmul b.2 N) (fsmul b.1 Mdet))) ≥ 0)

/-- the parallelogram: at the 4 corners of the tube of way Y, the K coordinates `(u', w')` lie in the ranges
  of the K tube -/
def insideOkX (tK : TubeX) (tY : Tube) : Bool :=
  let s := sdetK tK
  decide (tsg (fsmul s (detK tK)) = 1) && decide (0 < tY.dl) && decide (0 < tY.ulo.2) && decide (0 < tY.uhi.2) &&
  decide (0 < tY.r0.2) &&
  [tY.ulo, tY.uhi].all (fun U => [(-tY.r0.1, tY.r0.2), tY.r0].all (fun (W : Rat2) =>
    let Mdet := fsmul ((tY.dl : Int) * U.2 * W.2) (detK tK)
    let nu := nuQ tK tY U W; let nw := nwQ tK tY U W
    geQ s nu tK.ulo Mdet && geQ (-s) nu tK.uhi Mdet &&
    geQ s nw (-tK.r0.1, tK.r0.2) Mdet && geQ (-s) nw tK.r0 Mdet))

/-- the vertices: `dv_Y · v_K = dv_K · emb v_Y` entrywise (so the real vectors agree) -/
def vertsEqX (PK : PrmX) (PY : Prm) : Bool :=
  PK.verts.length == PY.verts.length &&
  (List.range PK.verts.length).all (fun v => (List.range 3).all (fun j =>
    fsmul PY.dv ((nth PK.verts v []).getD j tz) == fsmul PK.dv (emb ((nth PY.verts v []).getD j (PackLean.D28.fzero 2)))))

/-- everything that ties the K tubes of `PK` to the tubes of way Y of `PY` -/
def bridgeOkX (PK : PrmX) (PY : Prm) : Bool :=
  PK.tA.side == 0 && PK.tB.side == 1 &&
  cubeOkX PK.tA PY.tA && cubeOkX PK.tB PY.tB && insideOkX PK.tA PY.tA && insideOkX PK.tB PY.tB &&
  vertsEqX PK PY && PY.verts.all (fun v => v.all (·.length == 2)) && PY.tA.q.all (·.length == 2) &&
  PY.tB.q.all (·.length == 2)

end PackLean.A9q.LocalX
