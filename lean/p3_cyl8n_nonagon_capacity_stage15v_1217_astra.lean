import p3_cyl8n_nonagon_physical_stage15v_1217_astra
import p3_cyl8n_stage15y_capacity_profile_1217_astra

/-! CYL8N 15v4: exact capacity of the actual PackLean regular nonagon at
its two-copy minimum edge. K is an attained planar minimum, not a claimed
closed-form angle candidate. -/

namespace P3Cyl8NNonagonCapacity15v

open Set PackLean.Formal PackLean.NS5L
open P3Cyl8NSupport15c P3Cyl8NPlanar15l P3Cyl8NNonagonSpec15v P3Cyl8NNonagonModel15v
open P3Cyl8NNonagonPhysical15v P3Cyl8NPlacement15p
open scoped Pointwise

/-- On the certified normalized height interval, capacity is exactly
four at L = ρK, and exactly two otherwise.  The same formula holds
with or without reflections. -/
theorem physical_nonagon_minimum_and_capacity :
    ∃ K, P3Cyl8NLower15r.PlanarLeast wallBase K ∧
      Cyl8Planar.kappa ≤ K ∧ K < 1763/1000 ∧
      ∀ L : ℝ, 0 < L → Cyl8Planar.regularWallW 9 ≤ L / inr 9 →
        L / inr 9 ≤ PackLean.TS1.cyl8LongThreshold 1 →
      let s := inr 9 * P3Cyl8NExact15u.edge (L / inr 9) K
      (IsMinEdge (prism 9 L) cube 2 s ∧ IsMinEdgeRefl (prism 9 L) cube 2 s) ∧
      (∀ n : ℕ, (Fits (prism 9 L) cube n s ↔ n ≤ if L=inr 9*K then 4 else 2) ∧
        (FitsRefl (prism 9 L) cube n s ↔ n ≤ if L=inr 9*K then 4 else 2)) := by
  obtain ⟨K,hK,hlo,hhi,hmin⟩ := physical_nonagon_minima
  refine ⟨K,hK,hlo,hhi,?_⟩
  intro L hL hWL hT
  have hr : 0 < inr 9 := inr_pos (by norm_num)
  have hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' wallBase) w}
      (Cyl8Planar.regularWallW 9) := by
    rw [encode_wallBase]
    exact (Cyl8Planar.regular_wall_W_all_orders (by norm_num)).1
  have hDisk : ∀ q ∈ wallBase, ‖q‖ ≤ (109/100:ℝ) :=
    fun q hq => (wallBase_outer_disc q hq).trans (by norm_num)
  obtain ⟨_,hcap⟩ := P3Cyl8NProfile15y.transfer_minimum_and_capacity
    hDisk wallBase_inner_disc wallBase_convex wallBase_closed hW hK hhi.le hWL hT
  refine ⟨hmin L hL hWL hT,?_⟩
  intro n
  have hE : (L / inr 9 = K) ↔ L = inr 9*K := by
    rw [div_eq_iff hr.ne',mul_comm K]
  have hs : prism 9 L = inr 9 • UprightPrism (L / inr 9) wallBase := prism9_eq_smul_wallBase L
  rw [hs,fits_smul_iff hr.ne',fitsRefl_smul_iff hr.ne']
  simpa only [P3Cyl8NProfile15y.count,hE] using hcap n

#print axioms physical_nonagon_minimum_and_capacity

end P3Cyl8NNonagonCapacity15v

