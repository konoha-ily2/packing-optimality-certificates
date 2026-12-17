import cyl8n_regular_K_four_stage15t_1217_astra
import p3_cyl8n_all_order_stage15z_1217_astra

/-! Link exact planar K in the residue 4 mod 8 to the checked 3D regime theorem. -/
namespace P3Cyl8NRegularFour15t

open PackLean.Formal PackLean.NS5L Cyl8Planar
open P3Cyl8NRegularLarge15z (base encode_base)

theorem four_mod_eight_planarLeast {m t : ℕ} (hm : 3 ≤ m) (hmr : m=8*t+4) :
    P3Cyl8NLower15r.PlanarLeast (base m) (1+Real.cos (Real.pi/4)*radius m) := by
  unfold P3Cyl8NLower15r.PlanarLeast
  rw [encode_base]
  exact (regular_wall_K_four_mod_eight_stage15t hm hmr).1

theorem twelve_planarLeast :
    P3Cyl8NLower15r.PlanarLeast (base 12) (Real.sqrt 3) := by
  unfold P3Cyl8NLower15r.PlanarLeast
  rw [encode_base]
  exact regular_wall_K_twelve_stage15t.1

theorem physical_four_mod_eight_minimum_and_capacity {m t : ℕ}
    (hm : 8 ≤ m) (hmr : m=8*t+4) {L : ℝ}
    (hW : regularWallW m ≤ L / inr m) (hT : L / inr m ≤ PackLean.TS1.cyl8LongThreshold 1) :
    let K := 1+Real.cos (Real.pi/4)*radius m
    let s := inr m * P3Cyl8NExact15u.edge (L / inr m) K
    (IsMinEdge (prism m L) cube 2 s ∧ IsMinEdgeRefl (prism m L) cube 2 s) ∧
    (∀ n : ℕ, (Fits (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2) ∧
      (FitsRefl (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2)) := by
  obtain ⟨K,hK,_,_,_,h⟩ :=
    P3Cyl8NRegularAll15z.physical_regular_all_minimum_and_capacity hm
  have he := hK.unique (four_mod_eight_planarLeast (show 3 ≤ m by omega) hmr)
  simpa only [he] using h L hW hT

theorem physical_twelve_minimum_and_capacity {L : ℝ}
    (hW : 1 ≤ L / inr 12) (hT : L / inr 12 ≤ PackLean.TS1.cyl8LongThreshold 1) :
    let K := Real.sqrt 3
    let s := inr 12 * P3Cyl8NExact15u.edge (L / inr 12) K
    (IsMinEdge (prism 12 L) cube 2 s ∧ IsMinEdgeRefl (prism 12 L) cube 2 s) ∧
    (∀ n : ℕ, (Fits (prism 12 L) cube n s ↔ n ≤ if L=inr 12*K then 4 else 2) ∧
      (FitsRefl (prism 12 L) cube n s ↔ n ≤ if L=inr 12*K then 4 else 2)) := by
  obtain ⟨K,hK,_,_,_,h⟩ :=
    P3Cyl8NRegularAll15z.physical_regular_all_minimum_and_capacity (m:=12) (by norm_num)
  have he := hK.unique twelve_planarLeast
  have hw : regularWallW 12=1 := by simp only [regularWallW,ite_eq_left (by decide : 4∣(12:ℕ))]
  simpa only [he] using h L (by rwa [hw]) hT

#print axioms four_mod_eight_planarLeast
#print axioms twelve_planarLeast
#print axioms physical_four_mod_eight_minimum_and_capacity
#print axioms physical_twelve_minimum_and_capacity
end P3Cyl8NRegularFour15t
