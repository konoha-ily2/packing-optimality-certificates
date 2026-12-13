import PackLean.Formal.LocalW

/-!
# A12 F7: weak duality of one candidate at a real `S₀` (`cand_le_at`)

Design: `plan/A12_design.md` §5 F7 with C2 of the review A12r.  The candidate expression of `D16.candPolys`
is affine in `S* = num/den`:

  `FV P = den(S*) · F0V P − val(num(S*)) · GV P`        (**`FV_split`**)

with `F0V`, `GV` free of `S*` (`F0V = den(D0)·(dm·dn0·dn·dv·D0·N² + Σ_j A_j B_j)`,
`GV = den(D0)·dn·dv·N·Σ_j A_j`).  So `candPolys` built with `S* = 0/1` has value `F0V`, and with `1/1` the value
`F0V − GV` (**`candPolys_val_split`**).  `cand_le` of `LocalW` for the problem with `S* = 0/1` gives
`F0V ≤ GV·S`, i.e. for every real `S₀`

  `F0V − S₀·GV ≤ GV·(S − S₀)`                           (**`cand_le_at`**).
-/

namespace PackLean.A12

open PackLean.D28 (FE fzero fone nth QF)
open PackLean.D16 (Prob Cand candOk)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
  PackLean.Formal.LocalG PackLean.Formal.LocalW

noncomputable section

/-- The `S*`-free part of the candidate expression. -/
def F0V (P : Prob) (c : Cand) (e : ℕ → ℝ) (Nv : ℝ) : ℝ :=
  (P.d0.den : ℝ) * ((c.dm : ℝ) * P.dn0 * P.dn * P.dv * D0r P * (Nv * Nv) +
    ((List.range 3).map (fun j => AV P c e j * BV P c e j)).sum)

/-- The coefficient of `S*` (with the sign `−`). -/
def GV (P : Prob) (c : Cand) (e : ℕ → ℝ) (Nv : ℝ) : ℝ :=
  (P.d0.den : ℝ) * P.dn * P.dv * (Nv * sAV P c e)

/-- `P` with `S*` replaced by `q`. -/
def withS (P : Prob) (q : QF) : Prob := { P with sstar := q }

theorem FV_split {P : Prob} (hd : Dens P) (c : Cand) (e : ℕ → ℝ) (Nv : ℝ) :
    FV P c e Nv = (P.sstar.den : ℝ) * F0V P c e Nv - fval P.ps P.sstar.num * GV P c e Nv := by
  have hd0 : (P.d0.den : ℝ) ≠ 0 := by exact_mod_cast hd.d0.ne'
  have hd0n : fval P.ps P.d0.num = D0r P * P.d0.den := by unfold D0r; field_simp
  unfold FV F0V GV
  rw [hd0n]
  push_cast
  ring

/-- **The two polynomials of C2.** With `S* = 0/1` the candidate expression is `F0V`, with `S* = 1/1` it is
`F0V − GV`; so their difference is `−GV` and no factor `den(S*)` appears. -/
theorem candPolys_val_split {P : Prob} (hd : Dens P) (c : Cand) (e : ℕ → ℝ) (Nv : ℝ) :
    FV (withS P ⟨fzero P.nb, 1⟩) c e Nv = F0V P c e Nv ∧
      FV (withS P ⟨fone P.nb, 1⟩) c e Nv = F0V P c e Nv - fval P.ps (fone P.nb) * GV P c e Nv := by
  have hd' : Dens (withS P ⟨fzero P.nb, 1⟩) := ⟨hd.dn, hd.dv, hd.dn0, hd.dp, hd.d0, hd.sd, hd.td⟩
  have hd'' : Dens (withS P ⟨fone P.nb, 1⟩) := ⟨hd.dn, hd.dv, hd.dn0, hd.dp, hd.d0, hd.sd, hd.td⟩
  refine ⟨?_, ?_⟩
  · rw [FV_split hd']
    change ((1 : ℕ) : ℝ) * F0V P c e Nv - fval P.ps (fzero P.nb) * GV P c e Nv = _
    rw [fval_fzero]; push_cast; ring
  · rw [FV_split hd'']
    change ((1 : ℕ) : ℝ) * F0V P c e Nv - fval P.ps (fone P.nb) * GV P c e Nv = _
    push_cast; ring

/-- **One candidate at a real `S₀`.**  Every feasible `(R, t, S)` at a point with rotation entries
`e (3a + b) = N · R a b` and `A_j ≥ 0` has `F0V − S₀·GV ≤ GV·(S − S₀)`. -/
theorem cand_le_at {P : Prob} {c : Cand} (hwf : WF P) (hd : Dens P)
    (hc : candOk P c = true) (hm : ∀ v ∈ c.minv, LenV P.ps v)
    {e : ℕ → ℝ} {Nv : ℝ} (hNv : 0 < Nv) {R : M3}
    (he : ∀ a b : Fin 3, e (3 * a.val + b.val) = Nv * R a b) {t : E3} {S : ℝ}
    (hLP : polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S)
    (hA : ∀ j < 3, 0 ≤ AV P c e j) (S0 : ℝ) :
    F0V P c e Nv - S0 * GV P c e Nv ≤ GV P c e Nv * (S - S0) := by
  set P' := withS P ⟨fzero P.nb, 1⟩ with hP'
  have hwf' : WF P' := { hwf with sstar := by simp [P', withS, Len, fzero, hwf.nb] }
  have hd' : Dens P' := ⟨hd.dn, hd.dv, hd.dn0, hd.dp, hd.d0, hd.sd, hd.td⟩
  have h := cand_le (P := P') hwf' hd' (by norm_num [P', withS]) hc hm hNv he hLP hA
  have h1 : FV P' c e Nv = F0V P c e Nv := (candPolys_val_split hd c e Nv).1
  have h2 : cW P' c e Nv = GV P c e Nv := by
    have hs : sAV P c e = AV P c e 0 + AV P c e 1 + AV P c e 2 := by
      simp [sAV, List.range_succ]; ring
    change ((P.d0.den : ℝ) * ((1 : ℕ) : ℝ)) * (P.dn * P.dv * Nv * (AV P c e 0 + AV P c e 1 + AV P c e 2)) = _
    rw [GV, hs]; push_cast; ring
  have h3 : Ss P' = 0 := by
    change fval P.ps (fzero P.nb) / ((1 : ℕ) : ℝ) = 0
    rw [fval_fzero]; simp
  rw [h1, h2, h3] at h
  linarith

#assert_std_axioms PackLean.A12.cand_le_at PackLean.A12.candPolys_val_split

end

end PackLean.A12
