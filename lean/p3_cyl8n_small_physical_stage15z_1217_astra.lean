import p3_cyl8n_small_geometric_stage15z_1217_astra
import p3_cyl8n_regular_transfer_stage15z_1217_astra

/-! P3 15z-small: apply the actual unit-edge PackLean prism transport. -/
namespace P3Cyl8NRegularSmall15z

open PackLean.Formal PackLean.NS5L Cyl8Planar
open P3Cyl8NRegularLarge15z (base)

theorem physical_small_minimum_and_capacity {m : ℕ} (hm : 10 ≤ m) (hM : m ≤ 16) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧ (17/10:ℝ) ≤ K ∧ K < 174/100 ∧
      ∀ L : ℝ, regularWallW m ≤ L / inr m → L / inr m ≤ PackLean.TS1.cyl8LongThreshold 1 →
      let s := inr m * P3Cyl8NExact15u.edge (L / inr m) K
      (IsMinEdge (prism m L) cube 2 s ∧ IsMinEdgeRefl (prism m L) cube 2 s) ∧
      (∀ n : ℕ, (Fits (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2) ∧
        (FitsRefl (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2)) := by
  obtain ⟨K,hK,hlo,hhi⟩ := exists_small_regular_K hm hM
  refine ⟨K,hK,hlo,hhi,?_⟩
  intro L hW hT
  have hKhi : K ≤ (1763/1000:ℝ) := by linarith only [hhi]
  exact P3Cyl8NRegularTransfer15z.physical_regular_minimum_and_capacity_of_planar_bound
    (by omega) (radius_le_109_of_ge_ten hm) hK hKhi hW hT

#print axioms physical_small_minimum_and_capacity
end P3Cyl8NRegularSmall15z
