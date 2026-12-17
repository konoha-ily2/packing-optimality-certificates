import p3_cyl8n_regular_large_stage15z_1217_astra
import cyl8n_planar_support_facets_stage15d_1217_astra

/-! CYL8N 15t-odd: finite true facets suffice for the actual minimum.
Also establishes exact angular periodicity/reflection for the support
of an arbitrary normalized regular wall polygon. -/
namespace P3Cyl8NRegularFacet15t
open Real Set Cyl8Planar P3Cyl8NRegularLarge15z

noncomputable def facetNormal (m : ℕ) (f : Frame) (j : Fin m) : Plane := orient f (ray (normalAngle m j))

theorem facetNormal_unit (m : ℕ) {f : Frame} (hf : f∈frames) (j : Fin m) :
    facetNormal m f j∈circle := by
  change dot (orient f (ray (normalAngle m j))) (orient f (ray (normalAngle m j)))=1
  rw [orient_dot f hf]
  exact ray_mem_circle _

theorem imageBase_regular_eq_facets (m : ℕ) {f : Frame} (hf : f∈frames) :
    imageBase (regularWallPolygon m) f = halfspaceFamily (facetNormal m f) (fun _ => 1) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩ j
    change dot (orient f (ray (normalAngle m j))) (orient f x) ≤ 1
    rw [orient_dot f hf,dot_ray_entries]
    exact hx j
  · intro hz
    refine ⟨pull f z,?_,orient_pull f hf z⟩
    intro j
    have h := hz j
    change dot (orient f (ray (normalAngle m j))) z ≤ 1 at h
    rw [←dot_ray_entries,←orient_dot f hf,orient_pull f hf z]
    exact h

theorem any_pack_above_facet_bound {m : ℕ} {h : Plane→ℝ} {C k : ℝ}
    (hs : IsSupport (regularWallPolygon m) h)
    (hFacets : ∀ f∈frames, ∀ j : Fin m, C ≤ score (fun u=>h (pull f u)) (facetNormal m f j))
    (hf : FitsFamily (fun f : frames => imageBase (regularWallPolygon m) f.val) k) : C ≤ k := by
  obtain ⟨f₁,f₂,c₁,c₂,hFit₁,hFit₂,hDis⟩ := hf
  have one (f : Frame) (hf : f∈frames) (c : Plane)
      (he : (0:Plane)∉interior (placed c (imageBase (regularWallPolygon m) f)))
      (hFit : placed c (imageBase (regularWallPolygon m) f) ⊆ box k) : C ≤ k := by
    have H := imageBase_regular_eq_facets m hf
    have hs' := imageBase_support hs f
    rw [H] at he hFit hs'
    obtain ⟨j,hj⟩ := facet_score_lower_of_origin_excluded hs'
      (fun j => circle_nonzero (facetNormal_unit m hf j)) he hFit
    exact (hFacets f hf j).trans hj
  by_cases hz : (0:Plane)∈interior (placed c₁ (imageBase (regularWallPolygon m) f₁.val))
  · exact one f₂.val f₂.property c₂ (fun h0 => Set.disjoint_left.mp hDis hz h0) hFit₂
  · exact one f₁.val f₁.property c₁ hz hFit₁

/-- The only remaining geometric comparison can be phrased directly
on the actual regular polygon's finitely many oriented wall normals. -/
theorem regular_K_ge_of_facets {m : ℕ} {h : Plane→ℝ} {C K : ℝ}
    (hs : IsSupport (regularWallPolygon m) h)
    (hK : P3Cyl8NLower15r.PlanarLeast (base m) K)
    (hFacets : ∀ f∈frames, ∀ j : Fin m, C ≤ score (fun u=>h (pull f u)) (facetNormal m f j)) :
    C ≤ K := by
  unfold P3Cyl8NLower15r.PlanarLeast at hK
  rw [encode_base] at hK
  exact any_pack_above_facet_bound hs hFacets hK.1

private theorem support_value_of_arc {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (k : ℤ) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 2*beta m) :
    h (ray (2*beta m*(k:ℝ)+s)) = radius m*cos (s-beta m) := by
  have H := support_in_wall_arc hm k h0 h1
  obtain ⟨q,hq,hEq⟩ := (hs _).2
  obtain ⟨p,hp,hPEq⟩ := H.2
  exact le_antisymm (hEq ▸ H.1 q hq) (hPEq ▸ (hs _).1 p hp)

theorem support_ray_add_normal {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (θ : ℝ) (k : ℤ) :
    h (ray (θ+2*beta m*(k:ℝ)))=h (ray θ) := by
  let j : ℤ := ⌊θ/(2*beta m)⌋
  let s := wallRemainder m θ
  have hsB := wallRemainder_bounds (show 0 < m by omega) θ
  have h0 : 0 ≤ s := hsB.1
  have h1 : s ≤ 2*beta m := hsB.2.le
  have hθ : 2*beta m*(j:ℝ)+s=θ := by unfold s wallRemainder j; ring
  have hk : 2*beta m*((j+k:ℤ):ℝ)+s=θ+2*beta m*(k:ℝ) := by
    push_cast
    linarith only [hθ]
  rw [←hk,←hθ,support_value_of_arc hm hs (j+k) h0 h1,support_value_of_arc hm hs j h0 h1]

theorem support_ray_neg {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (θ : ℝ) :
    h (ray (-θ))=h (ray θ) := by
  let j : ℤ := ⌊θ/(2*beta m)⌋
  let s := wallRemainder m θ
  have hsB := wallRemainder_bounds (show 0 < m by omega) θ
  have h0 : 0 ≤ s := hsB.1
  have h1 : s ≤ 2*beta m := hsB.2.le
  have hθ : 2*beta m*(j:ℝ)+s=θ := by unfold s wallRemainder j; ring
  have hk : 2*beta m*((-j-1:ℤ):ℝ)+(2*beta m-s)= -θ := by
    push_cast
    linarith only [hθ]
  have hV := support_value_of_arc hm hs (-j-1) (s:=2*beta m-s) (sub_nonneg.mpr h1)
    (by linarith only [h0])
  rw [hk,show 2*beta m-s-beta m= -(s-beta m) by ring,cos_neg] at hV
  rw [hV,←hθ,support_value_of_arc hm hs j h0 h1]

theorem support_facet_one {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (j : Fin m) :
    h (ray (normalAngle m j))=1 := by
  have hβ := beta_pos (show 0 < m by omega)
  have H := support_value_of_arc hm hs (j.val:ℤ) (s:=0) le_rfl (by linarith)
  rw [add_zero,zero_sub,cos_neg,radius_cos hm] at H
  convert H using 2 <;> unfold normalAngle beta <;> push_cast <;> ring

#print axioms regular_K_ge_of_facets
#print axioms support_ray_add_normal
#print axioms support_ray_neg
end P3Cyl8NRegularFacet15t

