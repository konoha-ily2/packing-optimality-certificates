import p3_cyl8n_even_score_transport_1217_astra
import p3_cyl8n_facet_fold_stage15t_1217_astra
import p3_cyl8n_small_geometric_stage15z_1217_astra
import p3_cyl8n_regular_transfer_stage15z_1217_astra

/-! The actual exact planar two-copy half-side and physical unit-edge
    three-dimensional theorem for regular orders `m ≡ 2 (mod 4)`. -/
namespace P3Cyl8NEvenClosed15t

open Real Set Cyl8Planar
open P3Cyl8NEvenArcs15t P3Cyl8NEvenFolded15t P3Cyl8NEvenTransport15t
open P3Cyl8NRegularLarge15z P3Cyl8NRegularFacet15t P3Cyl8NFacetFold15t

/-- The closed expression obtained from the two signs α=±β/2 in the paper. -/
noncomputable def evenClosedK (m : ℕ) : ℝ :=
  let h := halfStep m
  eta/cos h+radius m*(cos h^2+evenSign m*sin h^3/cos h)

private theorem radius_le_109_even {m : ℕ} (hm : 10≤ m) : radius m ≤ (109:ℝ)/100 := by
  have hm3 : 3≤ m := by omega
  have hmR : (10:ℝ)≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ)< m := by linarith
  have hb0 := (beta_pos (show 0 < m by omega)).le
  have hb : beta m ≤ (63:ℝ)/200 := by
    unfold beta
    apply (div_le_iff₀ hmpos).2
    linarith [pi_lt_d2]
  have hsq := (sq_le_sq₀ hb0 (by norm_num : 0≤(63:ℝ)/200)).2 hb
  have hc : (19:ℝ)/20≤cos (beta m) := by
    linarith only [one_sub_sq_div_two_le_cos (x := beta m),hsq]
  have hh := mul_le_mul_of_nonneg_left hc (radius_pos hm3).le
  rw [radius_cos hm3] at hh
  linarith only [hh]

private theorem wall_inside_109_even {m : ℕ} (hm : 10≤ m) :
    regularWallPolygon m ⊆ disc (109/100) := by
  intro x hx
  have hR := radius_le_109_even hm
  have hR0 := (radius_pos (show 3≤ m by omega)).le
  have hx' := wall_outer_radius (show 3≤ m by omega) hx
  exact (show dot x x≤(radius m)^2 from hx').trans
    ((sq_le_sq₀ hR0 (by norm_num)).2 hR)

private theorem support_value {m : ℕ} (hm : 3≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (θ : ℝ) : h (ray θ)=raySupport m θ := by
  obtain ⟨ha,x,hx,hxE⟩ := regular_wall_directional_support hm θ
  obtain ⟨y,hy,hyE⟩ := (hs (ray θ)).2
  unfold raySupport
  exact le_antisymm (hyE ▸ ha y hy) (hxE ▸ (hs _).1 x hx)

/-- Exact planar least half-side, holding over all orthogonal image
    frames. The upper endpoint is attained by proper rotations. -/
theorem even_planar_closed {m : ℕ} (hm : 10≤ m) (hmod : m%8=2 ∨ m%8=6) :
    P3Cyl8NLower15r.PlanarLeast (base m) (evenClosedK m) ∧
    IsLeast {k | FitsFamily (fun f : properFrames => imageBase (regularWallPolygon m) f.val) k}
      (evenClosedK m) := by
  have hm3 : 3≤ m := by omega
  have hh : (regularWallPolygon m).Nonempty :=
    ⟨0,disc_one_subset_regular_wall m (interior_subset disc_one_interior_zero)⟩
  obtain ⟨h,hs⟩ := compact_support_exists (regular_wall_compact hm3) hh
  have he : foldedScore m (halfStep m)=evenClosedK m := even_folded_score_value hm hmod
  have hProper := proper_fit_at_even_candidate hm hs (wall_inside_109_even hm)
  rw [he] at hProper
  have hFacets (f : Frame) (hf : f∈frames) (j : Fin m) :
      evenClosedK m ≤ score (fun u => h (pull f u)) (facetNormal m f j) := by
    obtain ⟨t,ht,htEq⟩ := facet_score_folds hm3 hs hf j
    rw [htEq,support_value hm3 hs,support_value hm3 hs,←he]
    have H := even_folded_score_min hm hmod ht.1 ht.2
    change foldedScore m (halfStep m) ≤
      wallScore t (raySupport m (3*π/4+t)) (raySupport m (5*π/4+t)) at H
    unfold wallScore at H
    rwa [←mul_div_assoc] at H
  constructor
  · unfold P3Cyl8NLower15r.PlanarLeast
    rw [encode_base]
    exact ⟨fit_proper_to_all hProper,fun _ hk => any_pack_above_facet_bound hs hFacets hk⟩
  · exact ⟨hProper,fun _ hk => any_pack_above_facet_bound hs hFacets (fit_proper_to_all hk)⟩

private theorem evenK_lt_174 {m : ℕ} (hm : 10≤ m) (hmod : m%8=2 ∨ m%8=6) :
    evenClosedK m < (174:ℝ)/100 := by
  have hK := (even_planar_closed hm hmod).1
  by_cases hsmall : m ≤ 16
  · exact P3Cyl8NRegularSmall15z.actual_K_lt_174 hm hsmall hK
  · obtain ⟨K,hK',_,_,hhi⟩ := exists_regular_K (show 17≤ m by omega)
    have he : evenClosedK m=K := le_antisymm (hK.2 hK'.1) (hK'.2 hK.1)
    rwa [he]

open PackLean.Formal PackLean.NS5L

/-- The exact closed value of K in the minimum and capacity theorem for
    the actual PackLean regular prism of unit base edge. -/
theorem physical_even_closed_minimum_and_capacity {m : ℕ} (hm : 10≤ m)
    (hmod : m%8=2 ∨ m%8=6) {L : ℝ}
    (hWL : radius m * cos (beta m/2)≤L/inr m)
    (hT : L/inr m ≤ PackLean.TS1.cyl8LongThreshold 1) :
    let K := evenClosedK m
    let s := inr m * P3Cyl8NExact15u.edge (L / inr m) K
    (IsMinEdge (prism m L) cube 2 s ∧ IsMinEdgeRefl (prism m L) cube 2 s) ∧
      (∀ n : ℕ, (Fits (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2) ∧
       (FitsRefl (prism m L) cube n s ↔ n ≤ if L=inr m*K then 4 else 2)) := by
  have hm3 : 3≤ m := by omega
  have h2 : m%2=0 := by rcases hmod with h | h <;> omega
  have h4 : ¬4∣m := by
    intro hdvd
    have hx : m%4=0 := Nat.mod_eq_zero_of_dvd hdvd
    rcases hmod with h | h <;> omega
  have hW : regularWallW m ≤ L/inr m := by
    simpa only [regularWallW,ite_eq_right h4,ite_eq_left h2] using hWL
  exact P3Cyl8NRegularTransfer15z.physical_regular_minimum_and_capacity_of_planar_bound hm3
    (radius_le_109_even hm) (even_planar_closed hm hmod).1
    ((evenK_lt_174 hm hmod).le.trans (by norm_num)) hW hT

#print axioms even_planar_closed
#print axioms physical_even_closed_minimum_and_capacity

end P3Cyl8NEvenClosed15t
