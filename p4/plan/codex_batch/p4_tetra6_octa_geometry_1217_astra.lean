import p4_tetra_bound_1217
import p4_crosspoly_body_1217_astra
import p4_hadamard_from_axis_1217_dot
import p4_weak_separation_1217_astra

namespace TetraSixStrict
open scoped InnerProductSpace
open P4SimplexWalls

abbrev E := TetraSix.Space
noncomputable def K : Set E := P4CrosspolyBody.body 3

private theorem sign_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem sign_angle_sq (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (U : ∀ i, |⟪u, EuclideanSpace.single i (Real.sqrt 3)⟫_ℝ| ≤ 1)
    (W : ∀ i, |⟪w, EuclideanSpace.single i (Real.sqrt 3)⟫_ℝ| ≤ 1) :
    ⟪u,w⟫_ℝ ^ 2 = 1 ∨ ⟪u,w⟫_ℝ ^ 2 = 1/9 := by
  obtain ⟨a,ha,ea⟩ := P4CriticalSigns.critical_axis_tests_force_sign (by decide : 0 < 3) u hu (by exact_mod_cast U)
  obtain ⟨b,hb,eb⟩ := P4CriticalSigns.critical_axis_tests_force_sign (by decide : 0 < 3) w hw (by exact_mod_cast W)
  have ua : P4HadamardGeometry.signed a = u := by
    ext j
    simpa [P4HadamardGeometry.signed, P4HadamardGeometry.raw] using (ea j).symm
  have wb : P4HadamardGeometry.signed b = w := by
    ext j
    simpa [P4HadamardGeometry.signed, P4HadamardGeometry.raw] using (eb j).symm
  have eq := P4HadamardGeometry.signed_inner (by decide : 0 < 3) a b
  rw [ua,wb,Fin.sum_univ_three] at eq
  rw [eq]
  rcases sign_mul (ha 0) (hb 0) with q | q <;>
    rcases sign_mul (ha 1) (hb 1) with r | r <;>
    rcases sign_mul (ha 2) (hb 2) with s | s <;>
    rw [q,r,s] <;> norm_num

private theorem recenter (g : E ≃ᵃⁱ[ℝ] E) (x : E) :
    g x = g.linearIsometryEquiv x + g 0 := by
  have e := g.map_vadd (0:E) x
  change g (x+0) = g.linearIsometryEquiv x + g 0 at e
  simpa only [add_zero] using e

private theorem axis_tests_of_support (g : E ≃ᵃⁱ[ℝ] E) (u : E)
    (h : ∀ x ∈ g '' K, ⟪u,x⟫_ℝ ≤ ⟪u,g 0⟫_ℝ + 1) :
    ∀ i, |⟪g.linearIsometryEquiv.symm u, EuclideanSpace.single i (Real.sqrt 3)⟫_ℝ| ≤ 1 := by
  intro i
  let v : E := EuclideanSpace.single i (Real.sqrt 3)
  have mem : v ∈ K := P4CrosspolyBody.positive_axis_mem (d := 3) i
  have nmem : -v ∈ K := by
    change P4CrosspolyBody.l1 (-v) ≤ Real.sqrt (3:ℝ)
    change P4CrosspolyBody.l1 v ≤ Real.sqrt (3:ℝ) at mem
    simpa [P4CrosspolyBody.l1] using mem
  let R := g.linearIsometryEquiv
  have f (x : E) (hx : x ∈ K) : ⟪R.symm u,x⟫_ℝ ≤ 1 := by
    have q := h (g x) ⟨x,hx,rfl⟩
    rw [recenter g x,inner_add_right] at q
    have eq : ⟪u,R x⟫_ℝ = ⟪R.symm u,x⟫_ℝ := by
      conv_lhs => rw [← R.apply_symm_apply u]
      exact R.inner_map_map _ _
    have b : ⟪u,R x⟫_ℝ ≤ 1 := by linarith only [q]
    rwa [eq] at b
  apply abs_le.mpr
  have hneg := f (-v) nmem
  rw [inner_neg_right] at hneg
  exact ⟨by linarith only [hneg],f v mem⟩

/-- Only one wall and the contacting inball pair are needed. The unit wall normal
and the center direction both force signed octahedron facet normals. -/
theorem tangent_wall_angle (g h : E ≃ᵃⁱ[ℝ] E) (a : E) (ha : ‖a‖ = 1)
    (hw : ∀ x ∈ g '' K, ⟪a,x⟫_ℝ ≤ ⟪a,g 0⟫_ℝ + 1)
    (hd : Disjoint (interior (g '' K)) (interior (h '' K)))
    (hsep : dist (g 0) (h 0) = 2) :
    let z := (1/2 : ℝ) • (h 0 - g 0)
    ⟪a,z⟫_ℝ ^ 2 = 1 ∨ ⟪a,z⟫_ℝ ^ 2 = 1/9 := by
  let A := g '' K
  let B := h '' K
  let p := g 0
  let q := h 0
  let z := (1/2 : ℝ) • (q-p)
  change ⟪a,z⟫_ℝ ^ 2 = 1 ∨ ⟪a,z⟫_ℝ ^ 2 = 1/9
  have hqp : ‖q-p‖ = 2 := by simpa [p,q,dist_eq_norm,norm_sub_rev] using hsep
  have hz : ‖z‖ = 1 := by dsimp only [z]; rw [norm_smul,hqp]; norm_num
  have hA : Convex ℝ A := (P4CrosspolyBody.convex_body 3).affine_image g.toAffineEquiv.toAffineMap
  have hB : Convex ℝ B := (P4CrosspolyBody.convex_body 3).affine_image h.toAffineEquiv.toAffineMap
  have bA : Metric.closedBall p 1 ⊆ A :=
    P4PackingInballs.placed_closedBall_subset (P4CrosspolyBody.closedBall_subset 3) g
  have bB : Metric.closedBall q 1 ⊆ B :=
    P4PackingInballs.placed_closedBall_subset (P4CrosspolyBody.closedBall_subset 3) h
  have pA : p ∈ interior A := interior_maximal (Metric.ball_subset_closedBall.trans bA)
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  have qB : q ∈ interior B := interior_maximal (Metric.ball_subset_closedBall.trans bB)
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  obtain ⟨u,t,hu,fA,fB,_,_⟩ := PackLean.P4.weak_separator_unit_inner hA hB
    ⟨p,pA⟩ ⟨q,qB⟩ hd
  have up : p+u ∈ A := bA (by rw [Metric.mem_closedBall,dist_eq_norm]; simp [hu])
  have uq : q-u ∈ B := bB (by
    rw [Metric.mem_closedBall,dist_eq_norm,show q-u-q = -u by abel,norm_neg,hu])
  have ub := fA (p+u) up
  have lb := fB (q-u) uq
  rw [inner_add_right,real_inner_self_eq_norm_sq,hu,one_pow] at ub
  rw [inner_sub_right,real_inner_self_eq_norm_sq,hu,one_pow] at lb
  have hx : 1 ≤ ⟪u,z⟫_ℝ := by
    dsimp only [z]
    rw [real_inner_smul_right,inner_sub_right]
    linarith only [ub,lb]
  have eq : ⟪u,z⟫_ℝ = 1 := le_antisymm
    (by simpa [hu,hz] using real_inner_le_norm u z) hx
  have ueq : u = z := by
    have sq : ‖u-z‖ ^ 2 = 0 := by rw [norm_sub_sq_real,hu,hz,eq]; norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [sq]))
  have heq : ⟪u,q⟫_ℝ - ⟪u,p⟫_ℝ = 2 := by
    dsimp only [z] at eq
    rw [real_inner_smul_right,inner_sub_right] at eq
    linarith only [eq]
  have hs (x : E) (hx : x ∈ g '' K) : ⟪z,x⟫_ℝ ≤ ⟪z,g 0⟫_ℝ + 1 := by
    rw [← ueq]
    change ⟪u,x⟫_ℝ ≤ ⟪u,p⟫_ℝ + 1
    linarith only [fA x hx,lb,heq]
  let R := g.linearIsometryEquiv
  have G := sign_angle_sq (R.symm a) (R.symm z) (by simp [ha]) (by simp [hz])
    (axis_tests_of_support g a hw) (axis_tests_of_support g z hs)
  simpa only [LinearIsometryEquiv.inner_map_map] using G

/-- In normalized inradius units, a tight wall at a vertex and a tangent
centre whose coordinate in that wall grows by 3S are incompatible. -/
theorem no_vertex_inner_contact (v : Fin 4 → E) (hv : Gram 3 v)
    (a : ℝ) (ha : a = 1 + 7 / Real.sqrt 78)
    (g h : E ≃ᵃⁱ[ℝ] E) (j : Fin 4)
    (hw : ∀ x ∈ g '' K, ⟪-v j,x⟫_ℝ ≤ a)
    (hd : Disjoint (interior (g '' K)) (interior (h '' K)))
    (hsep : dist (g 0) (h 0) = 2)
    (hzero : TetraSix.coord v (3*(a-1)) (g 0) j = 0)
    (hthree : TetraSix.coord v (3*(a-1)) (h 0) j = 3*(3*(a-1))) : False := by
  have hvj := hv.1 j
  rw [real_inner_self_eq_norm_sq] at hvj
  have hunit : ‖-v j‖ = 1 := by rw [norm_neg]; nlinarith only [hvj,norm_nonneg (v j)]
  have he : ⟪-v j,g 0⟫_ℝ + 1 = a := by
    unfold TetraSix.coord at hzero
    rw [inner_neg_left]
    linarith only [hzero]
  have ht := tangent_wall_angle g h (-v j) hunit (by simpa only [he] using hw) hd hsep
  have hp : 0 < Real.sqrt (78:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hS : (3*(a-1))^2 = 147/26 := by
    rw [ha]
    ring_nf
    field_simp [hp.ne']
    nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (78:ℝ))]
  have e : ⟪-v j,(1/2 : ℝ) • (h 0 - g 0)⟫_ℝ = -(2*(3*(a-1))/7) := by
    unfold TetraSix.coord at hzero hthree
    rw [real_inner_smul_right,inner_neg_left,inner_sub_right]
    linarith only [hzero,hthree]
  dsimp only at ht
  rw [e] at ht
  rcases ht with q | q <;> nlinarith only [q,hS]

#print axioms sign_angle_sq
#print axioms tangent_wall_angle
#print axioms no_vertex_inner_contact
end TetraSixStrict
