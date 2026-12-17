import p3_cyl8n_nonagon_placement_stage15q_1217_astra
import cyl8n_regular_W_all_orders_stage15o_1217_astra
import p3_cyl8n_stage15l_planar_bridge_1217_astra

/-! CYL8N 15v: identify the tangent-wall and circumcircle-vertex models,
and pass the real planar optimum to the explicit nonagon witness. -/

open Set Real
open P3Cyl8NSupport15c P3Cyl8NNonagonPlacement15q P3Cyl8NNonagonK15q
open P3Cyl8NPlanar15l

namespace Cyl8Planar

noncomputable def finiteCorner (m : ℕ) (j : Fin m) : Plane := wallCorner m (j.val:ℤ)

noncomputable def cornerHull (m : ℕ) : Set Plane := convexHull ℝ (Set.range (finiteCorner m))

lemma wallCorner_in_finite {m : ℕ} (hm : 0 < m) (k : ℤ) :
    ∃ j : Fin m, wallCorner m k=finiteCorner m j := by
  let r : ℤ := k%(m:ℤ)
  let q : ℤ := k/(m:ℤ)
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  have hr0 : 0≤ r := Int.emod_nonneg k hmz.ne'
  have hrm : r < (m:ℤ) := Int.emod_lt_of_pos k hmz
  have hc : (r.toNat:ℤ)=r := Int.toNat_of_nonneg hr0
  have hrn : r.toNat < m := by
    have h : (r.toNat:ℤ) < (m:ℤ) := by rwa [hc]
    exact_mod_cast h
  let j : Fin m := ⟨r.toNat,hrn⟩
  have hj : (j.val:ℤ)=r := hc
  have he : (r:ℝ)+(q:ℝ)*(m:ℝ)=(k:ℝ) := by
    exact_mod_cast Int.emod_add_ediv_mul k (m:ℤ)
  have hθ : 2*beta m*(k:ℝ)+beta m=
      2*beta m*((j.val:ℤ):ℝ)+beta m+(q:ℝ)*(2*π) := by
    rw [hj,←he]
    have hp := congrArg (fun t : ℝ => 2*(q:ℝ)*t) (beta_mul_order hm)
    nlinarith only [hp]
  refine ⟨j,?_⟩
  unfold finiteCorner wallCorner
  rw [hθ,ray_periodic]

lemma support_dominated_by_corner {m : ℕ} (hm : 3 ≤ m) {x : Plane}
    (hx : x∈regularWallPolygon m) {v : Plane} (hv : v≠0) :
    ∃ j : Fin m, dot v x ≤ dot v (finiteCorner m j) := by
  let R : ℝ := Real.sqrt (dot v v)
  have hR0 : 0<R := Real.sqrt_pos.2 (dot_self_pos hv)
  have hR2 : R^2=dot v v := Real.sq_sqrt (dot_self_pos hv).le
  have hw : R⁻¹ • v ∈ circle := by
    change dot (R⁻¹ • v) (R⁻¹ • v)=1
    rw [dot_smul_left,dot_smul_right,←hR2,pow_two,←mul_assoc R⁻¹ R R,
      inv_mul_cancel₀ hR0.ne',one_mul,inv_mul_cancel₀ hR0.ne']
  obtain ⟨θ,hθ⟩ := circle_parameter_exists hw
  let k : ℤ := ⌊θ/(2*beta m)⌋
  let s := wallRemainder m θ
  have hs : 0≤ s ∧ s≤2*beta m :=
    ⟨(wallRemainder_bounds (show 0 < m by omega) θ).1,
      (wallRemainder_bounds (show 0 < m by omega) θ).2.le⟩
  have hθ' : 2*beta m*(k:ℝ)+s=θ := by unfold s wallRemainder k; ring
  have hD := (support_in_wall_arc hm k hs.1 hs.2).1 x hx
  rw [hθ'] at hD
  have hC : dot (ray θ) (wallCorner m k)=radius m*cos (s-beta m) := by
    unfold wallCorner
    rw [dot_smul_right,dot_ray,←hθ']
    congr 2
    ring
  obtain ⟨j,hj⟩ := wallCorner_in_finite (show 0 < m by omega) k
  refine ⟨j,?_⟩
  rw [←hC,hj,hθ,dot_smul_left,dot_smul_left] at hD
  exact le_of_mul_le_mul_left hD (inv_pos.mpr hR0)

/-- For every regular order at least three, the tangent-wall polygon is
exactly the convex hull of the finitely many consecutive-wall corners. -/
theorem cornerHull_eq_regularWallPolygon {m : ℕ} (hm : 3 ≤ m) :
    cornerHull m=regularWallPolygon m := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      exact wall_corner_mem hm _
    · have H : regularWallPolygon m =
          ⋂ j : Fin m, {x : Plane | dot (ray (normalAngle m j)) x≤1} := by
        ext x; simp [regularWallPolygon,dot_ray_entries]
      rw [H]
      apply convex_iInter
      intro j
      let f : Plane →ₗ[ℝ] ℝ := {
        toFun := dot (ray (normalAngle m j))
        map_add' := dot_add_right _
        map_smul' := fun t x => dot_smul_right _ x t }
      exact (convex_Iic (1:ℝ)).linear_preimage f
  · intro x hx
    by_contra hx'
    have hc : IsCompact (cornerHull m) := (Set.finite_range (finiteCorner m)).isCompact_convexHull ℝ
    obtain ⟨f,R,hf,hfx⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) hc.isClosed hx'
    let v : Plane := fun j => f (axis j 1)
    have hv : v≠0 := by
      intro h
      let j : Fin m := ⟨0,by omega⟩
      have hj : finiteCorner m j∈cornerHull m := subset_convexHull ℝ _ ⟨j,rfl⟩
      have hJ := hf _ hj
      rw [strongDual_as_dot f x] at hfx
      rw [strongDual_as_dot f (finiteCorner m j)] at hJ
      change R<dot v x at hfx
      change dot v (finiteCorner m j)<R at hJ
      rw [h] at hfx hJ
      simp only [dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hfx hJ
      linarith only [hfx,hJ]
    obtain ⟨j,hj⟩ := support_dominated_by_corner hm hx hv
    have hJ := hf _ (subset_convexHull ℝ _ ⟨j,rfl⟩)
    rw [strongDual_as_dot f x] at hfx
    rw [strongDual_as_dot f (finiteCorner m j)] at hJ
    change R<dot v x at hfx
    change dot v (finiteCorner m j)<R at hJ
    linarith only [hfx,hJ,hj]

end Cyl8Planar

namespace P3Cyl8NNonagonModel15v

local notation "C" => Cyl8Planar.regularWallPolygon 9

noncomputable def turnFrame : Cyl8Planar.Frame := (Cyl8Planar.ray (π/6),1)

theorem turnFrame_mem : turnFrame∈Cyl8Planar.frames :=
  ⟨Cyl8Planar.ray_mem_circle _, by simp [turnFrame]⟩

theorem turnFrame_ray (θ : ℝ) :
    Cyl8Planar.orient turnFrame (Cyl8Planar.ray θ)=Cyl8Planar.ray (π/6+θ) := by
  ext i; fin_cases i <;> simp [Cyl8Planar.orient,turnFrame,Cyl8Planar.ray,Real.cos_add,Real.sin_add]

theorem encoded_vertex (j : Fin 9) :
    encode (vertex j)=Cyl8Planar.orient turnFrame (Cyl8Planar.finiteCorner 9 j) := by
  have hRad : Cyl8Planar.radius 9=radius := by
    norm_num [Cyl8Planar.radius,Cyl8Planar.beta,radius,beta,one_div]
  have hAngle : π/6+(2*Cyl8Planar.beta 9*((j.val:ℤ):ℝ)+Cyl8Planar.beta 9)=vertexAngle j := by
    unfold Cyl8Planar.beta vertexAngle
    push_cast
    ring
  have hScal :
      Cyl8Planar.orient turnFrame (Cyl8Planar.finiteCorner 9 j) =
      Cyl8Planar.radius 9 • Cyl8Planar.orient turnFrame
        (Cyl8Planar.ray (2*Cyl8Planar.beta 9*((j.val:ℤ):ℝ)+Cyl8Planar.beta 9)) := by
    exact (Cyl8Planar.orientLinear turnFrame).map_smul _ _
  rw [hScal,turnFrame_ray,hAngle,hRad]
  ext i
  change vertex j i = _
  fin_cases i <;> simp [vertex,Cyl8Planar.ray,Pi.smul_apply,smul_eq_mul]

/-- The exact 15q vertex model is a proper planar rotation of the
normalized 15o tangent-wall polygon, expressed via the shared encode. -/
theorem nonagonBase_eq_rotated_wall :
    encode '' nonagonBase=Cyl8Planar.imageBase C turnFrame := by
  let T : E2 ≃ₗ[ℝ] Cyl8Planar.Plane := WithLp.linearEquiv 2 ℝ (Fin 2→ℝ)
  have ht : encode '' nonagonBase = convexHull ℝ (encode '' Set.range vertex) :=
    T.toLinearMap.toAffineMap.image_convexHull _
  have hr : Cyl8Planar.imageBase C turnFrame =
      convexHull ℝ (Cyl8Planar.orient turnFrame '' Set.range (Cyl8Planar.finiteCorner 9)) := by
    rw [←Cyl8Planar.cornerHull_eq_regularWallPolygon (by norm_num : 3≤9)]
    exact (Cyl8Planar.orientLinear turnFrame).toAffineMap.image_convexHull _
  rw [ht,hr,←Set.range_comp',←Set.range_comp']
  congr 1
  exact congrArg Set.range (funext encoded_vertex)

theorem nonagonBase_inner_disc (w : E2) (hw : ‖w‖≤1) : w∈nonagonBase := by
  have hW : encode w∈Cyl8Planar.disc 1 := by
    change Cyl8Planar.dot (encode w) (encode w) ≤ (1:ℝ)^2
    have h : Cyl8Planar.dot (encode w) (encode w)=‖w‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Cyl8Planar.dot]
      exact Finset.sum_congr rfl (fun i _ => by change w i*w i=(w i)^2; ring)
    rw [h]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hw
  have h := Cyl8Planar.imageBase_inner_disc (Cyl8Planar.disc_one_subset_regular_wall 9) turnFrame_mem hW
  rw [←nonagonBase_eq_rotated_wall] at h
  obtain ⟨u,hu,huw⟩ := h
  exact encode.injective huw ▸ hu

theorem nonagonBase_outer_disc {w : E2} (hw : w∈nonagonBase) : ‖w‖≤(1065/1000:ℝ) := by
  have hSub : nonagonBase⊆Metric.closedBall (0:E2) radius := by
    apply convexHull_min _ (convex_closedBall (0:E2) radius)
    rintro _ ⟨j,rfl⟩
    simp [Metric.mem_closedBall,dist_zero_right,vertex_norm]
  have h : ‖w‖≤radius := by simpa only [Metric.mem_closedBall,dist_zero_right] using hSub hw
  exact h.trans nonagon_radius_upper

/-- The K bound with exactly the stage-15o wall model and stage-15l
Fitting-family optimum predicate, not just the abstract mirror premise. -/
theorem regular_wall_nonagon_K_upper {K : ℝ}
    (hK : IsLeast {k | Cyl8Planar.FitsFamily (fun f : Cyl8Planar.frames =>
      Cyl8Planar.imageBase C f.val) k} K) : K<1763/1000 :=
  nonagon_K_upper (mirrorLowerBound_of_least_fitsFamily hK turnFrame turnFrame_mem
    nonagonBase_eq_rotated_wall)

/-- The same wall model in the Euclidean coordinates used by UprightPrism. -/
noncomputable def wallBase : Set E2 := encode ⁻¹' C

theorem encode_wallBase : encode '' wallBase=C := by
  exact Set.image_preimage_eq _ encode.surjective

/-- The exact expanded PlanarLeast predicate of the 15u origin theorem. -/
theorem wallBase_K_upper {K : ℝ}
    (hK : IsLeast {k | Cyl8Planar.FitsFamily (fun f : Cyl8Planar.frames =>
      Cyl8Planar.imageBase (encode '' wallBase) f.val) k} K) : K<1763/1000 := by
  rw [encode_wallBase] at hK
  exact regular_wall_nonagon_K_upper hK

end P3Cyl8NNonagonModel15v

#print axioms Cyl8Planar.cornerHull_eq_regularWallPolygon
#print axioms P3Cyl8NNonagonModel15v.nonagonBase_eq_rotated_wall
#print axioms P3Cyl8NNonagonModel15v.nonagonBase_inner_disc
#print axioms P3Cyl8NNonagonModel15v.nonagonBase_outer_disc
#print axioms P3Cyl8NNonagonModel15v.regular_wall_nonagon_K_upper

#print axioms P3Cyl8NNonagonModel15v.wallBase_K_upper

