import p4_simplex_pigeonhole_1217_astra
import p4_simplex_flag_cover_1217_astra
import p4_simplex_cell_geometry_1217_dot
import p4_simplex_walls_1217_astra
import p4_packing_inballs_1217_astra

/-! The P4 simplex centre theorem, combining the flag cover, regular Gram
geometry, the equality pigeonhole argument, and the reduction from actual
inball packings to the resulting centre configuration. -/
namespace P4SimplexCentre

open scoped BigOperators InnerProductSpace Pointwise
open P4SimplexFlagCover P4SimplexCell

section

variable {Γ E : Type*} [Fintype Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite convex hull has a convex combination over its *entire* indexing
type, padding the finite affine-combination witness by zero. -/
theorem full_hull_weights (v : Γ → E) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Γ → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      (∑ j, w j • v j) = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s,w,hn,hm,he⟩ := hx
  rw [affineCombination_eq_centerMass hm, Finset.centerMass_eq_of_sum_1 _ _ hm] at he
  let W (j : Γ) := if j ∈ s then w j else 0
  refine ⟨W, fun i => ?_, ?_, ?_⟩
  · by_cases hi : i ∈ s
    · simpa [W,hi] using hn i hi
    · simp [W,hi]
  · simpa only [W, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using hm
  · have hwv (j : Γ) : W j • v j = if j ∈ s then w j • v j else 0 := by
      by_cases hj : j ∈ s <;> simp [W,hj]
    simp_rw [hwv]
    rwa [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reindex every cell by the same finite type: inserting c before taking the
barycentre means that no invalid subset is ever used. -/
noncomputable def cellGenerator {d : ℕ} (v : Fin (d+1) → E) (c : Fin (d+1))
    (s : Finset (Fin (d+1))) : E :=
  generator v (insert c s)

theorem cell_hull_eq {d : ℕ} (v : Fin (d+1) → E) (c : Fin (d+1)) :
    barycentricMap v '' coordinateCell c = convexHull ℝ (Set.range (cellGenerator v c)) := by
  classical
  rw [image_coordinateCell_eq_convexHull]
  congr 1
  ext p
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,by simp [cellGenerator,Finset.insert_eq_of_mem hs,generator,one_div]⟩
  · rintro ⟨s,rfl⟩
    exact ⟨insert c s,by simp,by simp [cellGenerator,generator,one_div]⟩

theorem hull_point_has_cell_weights {d : ℕ} (v : Fin (d+1) → E) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ c : Fin (d+1), ∃ w : Finset (Fin (d+1)) → ℝ,
      (∀ A, 0 ≤ w A) ∧ (∑ A, w A) = 1 ∧
        (∑ A, w A • cellGenerator v c A) = x := by
  classical
  obtain ⟨u,hu0,hu1,hux⟩ := full_hull_weights v hx
  have hcu : u ∈ ⋃ c, coordinateCell c := by
    rw [← simplex_eq_iUnion_cells]
    exact ⟨hu0,hu1⟩
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hcu
  have hix : x ∈ convexHull ℝ (Set.range (cellGenerator v c)) := by
    rw [← cell_hull_eq]
    exact ⟨u,hc,hux⟩
  exact ⟨c,full_hull_weights _ hix⟩

theorem regular_simplex_normalized_centres {d n : ℕ} {S : ℝ}
    (hd : 2 ≤ d) (hn : d+1 < n) (hS : 0 ≤ S)
    (v : Fin (d+1) → E) (x : Fin n → E)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d:ℝ))
    (hx : ∀ i, x i ∈ convexHull ℝ (Set.range v))
    (hsep : ∀ i j, i ≠ j → 2 ≤ S*‖x i-x j‖) :
    2 ≤ S ∧ (S=2 → n=d+2 ∧
      Set.range (fun k => S • x k) = insert 0 (Set.range (fun c => S • v c))) := by
  classical
  choose cell w h0 h1 hw using fun i => hull_point_has_cell_weights v (hx i)
  have hv (i : Fin (d+1)) : ‖v i‖=1 := by
    have h := hv1 i
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h, norm_nonneg (v i)]
  have hgeom (c : Fin (d+1)) (A B : Finset (Fin (d+1))) :=
    generator_cell_geometry hd v hv1 hv2
      (show c ∈ insert c A from Finset.mem_insert_self _ _)
      (show c ∈ insert c B from Finset.mem_insert_self _ _)
  have hnorm (c : Fin (d+1)) (A : Finset (Fin (d+1))) :=
    generator_cell_norm hd v hv1 hv2 (show c ∈ insert c A from Finset.mem_insert_self _ _)
  exact P4SimplexPigeonhole.simplex_centres hS hn x cell (cellGenerator v) v w hv h0 h1
    (fun i => (hw i).symm) (fun c A B => (hgeom c A B).1) (fun c A B => (hgeom c A B).2)
    (fun c A => (hnorm c A).1) (fun c A => (hnorm c A).2) hsep

/-- Geometric centre theorem in physical units. At least d+2 points with
pairwise distance 2r require scale S ≥ 2r. At equality, there are exactly d+2
points, and the centre set consists of the origin and every scaled vertex. -/
theorem regular_simplex_centres {d n : ℕ} {r S : ℝ}
    (hd : 2 ≤ d) (hn : d+1 < n) (hr : 0 < r) (hS : 0 ≤ S)
    (v : Fin (d+1) → E) (p : Fin n → E)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d:ℝ))
    (hp : ∀ i, p i ∈ S • convexHull ℝ (Set.range v))
    (hsep : ∀ i j, i ≠ j → 2*r ≤ ‖p i-p j‖) :
    2*r ≤ S ∧ (S=2*r → n=d+2 ∧
      Set.range p = insert 0 (Set.range (fun c => S • v c))) := by
  classical
  choose x hxin hxe using fun i => Set.mem_smul_set.mp (hp i)
  have ht (i j : Fin n) (hij : i ≠ j) : 2 ≤ (S/r)*‖x i-x j‖ := by
    have h := hsep i j hij
    rw [← hxe i,← hxe j,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hS] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact h
  obtain ⟨hlo,hcrit⟩ := regular_simplex_normalized_centres hd hn (div_nonneg hS hr.le)
    v x hv1 hv2 hxin ht
  refine ⟨(le_div_iff₀ hr).1 hlo,fun hSr => ?_⟩
  have he : S/r=2 := (div_eq_iff hr.ne').2 hSr
  obtain ⟨hc,hset⟩ := hcrit he
  refine ⟨hc,?_⟩
  have hxe' (i : Fin n) : p i = r • ((S/r) • x i) := by
    rw [smul_smul, mul_div_cancel₀ _ hr.ne',hxe i]
  have hv' (c : Fin (d+1)) : S • v c = r • ((S/r) • v c) := by
    rw [smul_smul,mul_div_cancel₀ _ hr.ne']
  ext q
  constructor
  · rintro ⟨i,rfl⟩
    have hmem : (S/r) • x i ∈ insert 0 (Set.range (fun c => (S/r) • v c)) :=
      hset ▸ (show (S/r) • x i ∈ Set.range (fun k => (S/r) • x k) from ⟨i,rfl⟩)
    rcases Set.mem_insert_iff.mp hmem with e | ⟨c,e⟩
    · simp [hxe' i,e]
    · exact Set.mem_insert_of_mem _ ⟨c,by
        change S • v c = p i
        rw [hv' c,hxe' i]
        exact congrArg (fun z : E => r • z) e⟩
  · intro hq
    rcases Set.mem_insert_iff.mp hq with rfl | ⟨c,rfl⟩
    · have hmem : (0:E) ∈ Set.range (fun i => (S/r) • x i) :=
        hset.symm ▸ Set.mem_insert _ _
      obtain ⟨i,hi⟩ := hmem
      exact ⟨i,by simp [hxe' i,hi]⟩
    · have hmem : (S/r) • v c ∈ Set.range (fun i => (S/r) • x i) :=
        hset.symm ▸ Set.mem_insert_of_mem _ ⟨c,rfl⟩
      obtain ⟨i,hi⟩ := hmem
      exact ⟨i,by
        change p i = S • v c
        rw [hxe' i,hv' c]
        exact congrArg (fun z : E => r • z) hi⟩

end

/-! Physical inball corollary. For a regular d-simplex with unit vertex
directions, inward wall displacement by r changes its inradius from a to a-r. -/
section Packing

variable {d : ℕ}

theorem regular_simplex_inball_packing {n : ℕ} {a r : ℝ}
    (hd : 2 ≤ d) (hn : d+1 < n) (hr : 0 < r)
    (v : Fin (d+1) → EuclideanSpace ℝ (Fin d))
    (hv : P4SimplexWalls.Gram d v)
    (K : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hin : Metric.closedBall z r ⊆ K)
    (hfit : ∀ i, g i '' K ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ a})
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K))) :
    r+(2*r)/(d:ℝ) ≤ a ∧ (a=r+(2*r)/(d:ℝ) → n=d+2 ∧
      Set.range (fun i => g i z) = insert 0 (Set.range (fun j => (2*r) • v j))) := by
  have hdpN : 0 < d := by omega
  have hdp : (0:ℝ) < d := by exact_mod_cast hdpN
  have hvnorm (j : Fin (d+1)) : ‖-v j‖=1 := by
    rw [norm_neg]
    have h := hv.1 j
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h,norm_nonneg (v j)]
  obtain ⟨hsep,hwalls⟩ := P4PackingInballs.packing_inball_centers hin hr.le g hfit hdis
    (fun j => -v j) (fun _ => a) hvnorm (fun _ hx => hx)
  let i₀ : Fin n := ⟨0,by omega⟩
  let S := (d:ℝ)*(a-r)
  have he : S/(d:ℝ)=a-r := by
    dsimp only [S]
    field_simp
  have hw (i : Fin n) (j : Fin (d+1)) : -⟪v j,g i z⟫_ℝ ≤ S/(d:ℝ) := by
    rw [he,← inner_neg_left]
    exact hwalls i j
  have hS : 0 ≤ S := P4SimplexWalls.wall_scale_nonneg hdpN hv (g i₀ z) (hw i₀)
  have hq (i : Fin n) : g i z ∈ S • convexHull ℝ (Set.range v) :=
    (P4SimplexWalls.euclidean_mem_nonneg_scaled_convexHull_iff_walls
      hdpN hv hS (g i z)).2 (hw i)
  obtain ⟨hb,hcrit⟩ := regular_simplex_centres hd hn hr hS v
    (fun i => g i z) hv.1 hv.2 hq (by simpa only [dist_eq_norm] using hsep)
  have hbare : (2*r)/(d:ℝ) ≤ a-r := (div_le_iff₀ hdp).2 (by simpa only [S,mul_comm] using hb)
  refine ⟨by linarith,fun heq => ?_⟩
  have hScrit : S=2*r := by
    have h : a-r=(2*r)/(d:ℝ) := by linarith only [heq]
    rw [show S=(d:ℝ)*(a-r) from rfl,h,mul_div_cancel₀ _ hdp.ne']
  obtain ⟨hc,hc'⟩ := hcrit hScrit
  exact ⟨hc,by simpa only [hScrit] using hc'⟩

end Packing

#print axioms full_hull_weights
#print axioms cell_hull_eq
#print axioms hull_point_has_cell_weights
#print axioms regular_simplex_normalized_centres
#print axioms regular_simplex_centres
#print axioms regular_simplex_inball_packing

end P4SimplexCentre
