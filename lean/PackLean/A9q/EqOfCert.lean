import PackLean.A9q.Upper
import PackLean.A9q.FarX

/-!
# A9q: the equality from a certificate at `c₀` (the last step of stage 5)

`eq_of_cert`: a `TetCert` of the piece at the exact scale `c₀` (what `FarX.far_certX` gives with the
local part `HLocX`) and the exact fit `Upper.upper_fit_s0` give `dodintet_n02_eq`
(`IsMinEdge dod tet 2 s₀`, `Formal/SpecEq.lean`).
-/

namespace PackLean.A9q.EqOfCert

open PackLean.A9q PackLean.A9q.FarX PackLean.A9q.KChecks
open PackLean.Formal
open PackLean.Formal.TetReduction (TetCert)
open PackLean.Formal.TetFar (VV)
open PackLean.D45DT (toProb)

theorem verts_eq : PX.verts = Polytope.dodVerts := by decide +kernel
theorem dv_eq : PX.dv = 4 := by decide +kernel

/-- **`dodintet_n02_eq` from a certificate at `c₀`.** -/
theorem eq_of_cert (hcert : TetCert (VV (toProb PX)) PX.verts.length c0X) : dodintet_n02_eq := by
  rw [verts_eq, DTCase.dodVerts_length] at hcert
  have hs : dodintet_s0 = 2 * √2 * c0X := by rw [Upper.s0_eq, s0expr_eq]; rfl
  have hc := c0_pos
  refine ⟨⟨by rw [hs]; unfold c0X; positivity, Upper.upper_fit_s0⟩, fun s ⟨h0, hf⟩ => ?_⟩
  have hl := DTCase.dt_lower verts_eq dv_eq hcert h0 hf
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hs]
  calc 2 * √2 * c0X ≤ 2 * √2 * (s * (√2 / 4)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = s := by linear_combination (s / 2) * hsq

/-- With the far trees (`BunX/All.lean` gives `RecsOkX recsAll`) only the local part is left. -/
theorem eq_of_local (hloc : HLocX) {ntoks : List Char} {recs : List PackLean.D45DT.FBoxL}
    (hn : (PackLean.D45DT.ntreeRunL PX.nd ntoks (recs.map fun r => DTCover.cornersN r.nb)).1 = true)
    (hb : RecsOkX recs) : dodintet_n02_eq :=
  eq_of_cert (far_certX hloc hn hb)

end PackLean.A9q.EqOfCert

#assert_std_axioms PackLean.A9q.EqOfCert.eq_of_cert PackLean.A9q.EqOfCert.eq_of_local
