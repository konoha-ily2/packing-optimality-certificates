import p3_cyl8n_regular_physical_stage15z_1217_astra

/-! CYL8N 15z physical transport, abstract in the upper bound on a
regular order's real planar optimum. Small-order certificates can
instantiate it without introducing geometric assumptions. -/
namespace P3Cyl8NRegularTransfer15z

open Set PackLean.Formal PackLean.NS5L Cyl8Planar
open P3Cyl8NPlacement15p P3Cyl8NRegularLarge15z P3Cyl8NNonagonPhysical15v
open P3Cyl8NRegularPhysical15z P3Cyl8NPlanar15l
open scoped Pointwise

theorem physical_regular_minimum_and_capacity_of_planar_bound {m : ℕ} (hm : 3 ≤ m)
    (hR : radius m ≤ (109/100:ℝ)) {K : ℝ}
    (hK : P3Cyl8NLower15r.PlanarLeast (base m) K) (hKhi : K≤1763/1000)
    {L : ℝ} (hW : regularWallW m ≤ L / inr m)
    (hT : L / inr m ≤ PackLean.TS1.cyl8LongThreshold 1) :
    let s := inr m * P3Cyl8NExact15u.edge (L / inr m) K
    (IsMinEdge (prism m L) cube 2 s ∧ IsMinEdgeRefl (prism m L) cube 2 s) ∧
    (∀ n : ℕ, (Fits (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2) ∧
      (FitsRefl (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2)) := by
  have hr : 0 < inr m := inr_pos hm
  have hE : (L / inr m = K) ↔ L = inr m*K := by rw [div_eq_iff hr.ne',mul_comm K]
  have hP : ∀ q∈base m, ‖q‖≤(109/100:ℝ) := fun q hq =>
    (base_outer_radius hm q hq).trans hR
  have hw : IsLeast {w | SingleFits frames (encode '' base m) w} (regularWallW m) := by
    rw [encode_base]
    exact (regular_wall_W_all_orders hm).1
  obtain ⟨⟨hf,hfr⟩,hcap⟩ := P3Cyl8NProfile15y.transfer_minimum_and_capacity
    hP (base_inner_disc m) (base_convex hm) (base_closed hm) hw hK hKhi hW hT
  dsimp only
  rw [prism_eq_smul_base hm]
  refine ⟨⟨minEdge_scale_of hr (fun _ => fits_smul_iff hr.ne') hf,
    minEdge_scale_of hr (fun _ => fitsRefl_smul_iff hr.ne') hfr⟩,?_⟩
  intro n
  rw [fits_smul_iff hr.ne',fitsRefl_smul_iff hr.ne']
  simpa only [P3Cyl8NProfile15y.count,hE] using hcap n

theorem physical_regular_relaxed_minimum_and_capacity {m : ℕ} (hm : 13 ≤ m) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧ kappa ≤ K ∧
      K ≤ kappa*radius m ∧ K < 1763/1000 ∧
      ∀ L : ℝ, regularWallW m ≤ L / inr m → L / inr m ≤ PackLean.TS1.cyl8LongThreshold 1 →
      let s := inr m * P3Cyl8NExact15u.edge (L / inr m) K
      (IsMinEdge (prism m L) cube 2 s ∧ IsMinEdgeRefl (prism m L) cube 2 s) ∧
      (∀ n : ℕ, (Fits (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2) ∧
        (FitsRefl (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2)) := by
  obtain ⟨K,hK,hlo,hR,hhi⟩ := exists_regular_K_relaxed hm
  refine ⟨K,hK,hlo,hR,hhi,?_⟩
  intro L hW hT
  exact physical_regular_minimum_and_capacity_of_planar_bound (by omega)
    (bounds_radius_and_kappa_relaxed hm).1 hK hhi.le hW hT

#print axioms physical_regular_minimum_and_capacity_of_planar_bound
#print axioms physical_regular_relaxed_minimum_and_capacity

end P3Cyl8NRegularTransfer15z

