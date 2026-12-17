import p3_cyl8n_octuple_stage15z_1217_astra
import p3_cyl8n_small_physical_stage15z_1217_astra

/-! P3 15z dispatcher: the actual planar K exists and supplies the fully
verified physical profile at every regular order m ≥ 8. This does not assert
all the closed forms for K. -/
namespace P3Cyl8NRegularAll15z

open PackLean.Formal PackLean.NS5L Cyl8Planar
open P3Cyl8NRegularLarge15z (base)
open P3Cyl8NRegularOctuple15z P3Cyl8NRegularSmall15z

theorem regular_all_planar_bound {m : ℕ} (hm : 8 ≤ m) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧
      (17/10:ℝ) ≤ K ∧ K < 1763/1000 ∧ (m≠9 → K < 174/100) := by
  have hκ := P3Cyl8NNonagonSpec15v.kappa_lower_170
  by_cases h8 : m=8
  · subst m
    exact ⟨kappa,octuple_planarLeast (by norm_num) (by decide),hκ,
      kappa_lt_174.trans (by norm_num),fun _ => kappa_lt_174⟩
  by_cases h9 : m=9
  · subst m
    obtain ⟨K,hK,hL,hU⟩ := P3Cyl8NNonagonSpec15v.exists_wallBase_K
    change P3Cyl8NLower15r.PlanarLeast (base 9) K at hK
    exact ⟨K,hK,hκ.trans hL,hU,fun h => (h rfl).elim⟩
  have h10 : 10≤ m := by omega
  by_cases h16 : m≤16
  · obtain ⟨K,hK,hL,hU⟩ := exists_small_regular_K h10 h16
    exact ⟨K,hK,hL,hU.trans (by norm_num),fun _ => hU⟩
  · obtain ⟨K,hK,hL,_,hU⟩ := P3Cyl8NRegularLarge15z.exists_regular_K (m:=m) (by omega)
    exact ⟨K,hK,hκ.trans hL,hU.trans (by norm_num),fun _ => hU⟩

/-- The optimal two-copy edge and capacity for the actual unit-edge regular
prism, for all orders treated in the paper and throughout the height window.
The one-copy planar W is explicit; K is a true attained planar minimum. -/
theorem physical_regular_all_minimum_and_capacity {m : ℕ} (hm : 8 ≤ m) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧
      (17/10:ℝ) ≤ K ∧ K < 1763/1000 ∧ (m≠9 → K < 174/100) ∧
      ∀ L : ℝ, regularWallW m ≤ L / inr m → L / inr m ≤ PackLean.TS1.cyl8LongThreshold 1 →
      let s := inr m * P3Cyl8NExact15u.edge (L / inr m) K
      (IsMinEdge (prism m L) cube 2 s ∧ IsMinEdgeRefl (prism m L) cube 2 s) ∧
      (∀ n : ℕ, (Fits (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2) ∧
        (FitsRefl (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2)) := by
  obtain ⟨K,hK,hL,hU,hCommon⟩ := regular_all_planar_bound hm
  refine ⟨K,hK,hL,hU,hCommon,?_⟩
  intro L hW hT
  exact P3Cyl8NRegularTransfer15z.physical_regular_minimum_and_capacity_of_planar_bound
    (by omega) (radius_le_109_of_ge_eight hm) hK hU.le hW hT

#print axioms regular_all_planar_bound
#print axioms physical_regular_all_minimum_and_capacity
end P3Cyl8NRegularAll15z
