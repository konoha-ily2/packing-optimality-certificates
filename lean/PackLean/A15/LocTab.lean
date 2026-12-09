import PackLean.A15.LocCore

/-!
# A15 stage 2: building the candidate polynomial from a per-centre table, `locPXT` (adopted as the official form on 2026-12-06)

The heavy parts of `locPX` (building M(q), the products S·Q and κ̃·Q) are gathered into one table `CenTab` per centre, so that each candidate needs only sums and
small products (design notes §15.3, item 2). In the bundling, `mkTab side (centerMQX i) = tabI` is proved once per centre,
and `surOk` for each candidate is run on `locPXT side tabI (decCand code)` (30 s and 4.7 GB memory peak per candidate; figures from §15.2).
The value lemmas (`LocSound`) are proved directly for `locPXT side (mkTab side MQ)` (not via `locPX`).
Same definitions as the trial file `Test/TabDef.lean`.
-/

namespace PackLean.A15

open PackLean.D40 (Poly padd psmul psub psum pmul nth bvec vsub mv2 dotIP dotPP Cand)
open PackLean.A15.ConstsData

structure CenTab where
  mv : List (List Poly)    -- mv2 M v (v < 4)
  sQ : Poly                -- S·Q
  nsQ : Poly               -- (n·b₂)·S·Q
  kQ : Poly                -- κ̃·KDX·Q
  deriving DecidableEq

def mkTab (side : Nat) (MQ : List Poly × Poly) : CenTab :=
  let n := nPoly6 side
  let nb2 := psum (List.zipWith (fun x y => psmul x y) (nth bvec 2 []) n)
  let sQ := pmul (gpoly SUP) MQ.2
  ⟨(List.range 4).map (mv2 MQ.1), sQ, pmul nb2 sQ, pmul kapPX MQ.2⟩

def locPXT (side : Nat) (T : CenTab) (c : Cand) : Poly :=
  let sd := SD; let KD := KDX
  let mv (v : Nat) : List Poly := nth T.mv v []
  if c.typ == 2 then
    psub (psmul sd (psum ((List.range 4).map (fun f => dotIP (nth bvec f []) (mv (nth c.vs f 0))))))
         (psmul 4 T.sQ)
  else
    let n := nPoly6 side
    let mue := c.mu
    let b2 := nth bvec 2 []
    let nI (w : List Int) : Poly := psum (List.zipWith (fun x y => psmul x y) w n)
    let t0 := psmul (4 * sd * KD) (dotPP n (mv c.top))
    let tf := psum ((List.range 4).map (fun f =>
      let bf := nth bvec f []
      pmul (padd (nI (vsub b2 bf)) (pconst6 mue)) (psmul (sd * KD) (dotIP bf (mv (nth c.vs f 0))))))
    let sg : Int := if side == 0 then -1 else 1
    psum [t0, tf, psmul (-(4 * KD)) (padd T.nsQ (psmul mue T.sQ)), psmul (sg * 8 * sd) T.kQ]

/-- Item passed to the current checker (`D40.lstep`): whether the candidate shape passes, and the substitute item (e₀′, Λ′). -/
def itemX (P : PackLean.D40.Prm) (side : Nat) (tube : Bool) (code : Nat) (ents : List SEnt) :
    Bool × Poly × Poly :=
  (PackLean.D40.candOkLoc P side code, itemOf tube ents)

end PackLean.A15
