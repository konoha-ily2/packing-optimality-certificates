import p3_cyl8n_nonagon_K_stage15q_1217_astra
import p3_cyl8n_chart_15c4_astra

/-! Exact two-copy witness for the oriented nonagon given by its nine
circumcircle vertices. This proves the K upper bound without optimality
or the degree/classification of other candidate orientations. -/

open Real Set P3Cyl8NSupport15c P3Cyl8NPlanar15c P3Cyl8NChart15c P3Cyl8NNonagonK15q

namespace P3Cyl8NNonagonPlacement15q

noncomputable def radius : ℝ := 1/cos beta
noncomputable def vertexAngle (i : Fin 9) : ℝ := (5+4*(i.val:ℝ))*π/18
noncomputable def vertex (i : Fin 9) : E2 :=
  !₂[radius*cos (vertexAngle i),radius*sin (vertexAngle i)]
noncomputable def nonagonBase : Set E2 := convexHull ℝ (Set.range vertex)
noncomputable def nearX : ℝ := cos (beta/2)/cos beta
noncomputable def diagonalNormal : E2 := !₂[Real.sqrt 3/2,1/2]

lemma cos_beta_pos : 0<cos beta := lt_of_lt_of_le (by norm_num) cos_beta_bounds.1

lemma radius_pos : 0<radius := div_pos one_pos cos_beta_pos

/-- Reduces the angle j*π/18 by the elementary evenness and period of cos. -/
def Reduced (D : ℕ) (j : ℤ) : Prop :=
  ∃ d : Fin 19, D≤d.val ∧ ∃ m : Fin 3,
    j=(d.val:ℤ)+36*((m.val:ℤ)-1) ∨ j=-(d.val:ℤ)+36*((m.val:ℤ)-1)

lemma reduced_v (i : Fin 9) : Reduced 2 (2+4*(i.val:ℤ)) := by
  unfold Reduced
  fin_cases i <;> decide

lemma reduced_x (i : Fin 9) : Reduced 1 (-13+4*(i.val:ℤ)) := by
  unfold Reduced
  fin_cases i <;> decide

lemma reduced_y (i : Fin 9) : Reduced 2 (-22+4*(i.val:ℤ)) := by
  unfold Reduced
  fin_cases i <;> decide

lemma cos_period_int (i j : ℤ) :
    cos (((i+36*j:ℤ):ℝ)*π/18)=cos ((i:ℝ)*π/18) := by
  rw [show (((i+36*j:ℤ):ℝ)*π/18)=(i:ℝ)*π/18+(j:ℝ)*(2*π) by push_cast; ring]
  exact Real.cos_add_int_mul_two_pi _ _

lemma cos_le_of_reduced {D : ℕ} {j : ℤ} (h : Reduced D j) :
    cos ((j:ℝ)*π/18) ≤ cos ((D:ℝ)*π/18) := by
  obtain ⟨d,hd,m,hm⟩ := h
  have hd' : (d.val:ℝ)≤18 := by exact_mod_cast Nat.le_of_lt_succ d.isLt
  have hD' : (D:ℝ)≤d.val := by exact_mod_cast hd
  have hCos : cos ((d.val:ℝ)*π/18) ≤ cos ((D:ℝ)*π/18) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · apply (div_le_iff₀ (by norm_num : (0:ℝ)<18)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hd' Real.pi_pos.le]
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD' Real.pi_pos.le) (by norm_num)
  rcases hm with hm|hm
  · rw [hm,cos_period_int]
    simpa using hCos
  · rw [hm,cos_period_int]
    push_cast
    rw [show -(d.val:ℝ)*π/18=-((d.val:ℝ)*π/18) by ring, Real.cos_neg]
    exact hCos

lemma vertex_norm (i : Fin 9) : ‖vertex i‖=radius := by
  apply (sq_eq_sq₀ (norm_nonneg _) radius_pos.le).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  change (radius*cos (vertexAngle i))^2+(radius*sin (vertexAngle i))^2=radius^2
  nlinarith only [congrArg (fun s : ℝ => radius^2*s) (Real.sin_sq_add_cos_sq (vertexAngle i))]

lemma vertex_normal (i : Fin 9) : inner ℝ diagonalNormal (vertex i) ≤ 1 := by
  rw [dot_two]
  change (Real.sqrt 3/2)*(radius*cos (vertexAngle i))+
    (1/2:ℝ)*(radius*sin (vertexAngle i))≤1
  have hEq : vertexAngle i-π/6=((2+4*(i.val:ℤ):ℤ):ℝ)*π/18 := by
    unfold vertexAngle
    push_cast
    ring
  have hCos := cos_le_of_reduced (reduced_v i)
  norm_num at hCos
  have hCos' : cos (vertexAngle i-π/6)≤cos beta := by
    rw [hEq]
    push_cast
    have he : (2:ℝ)*π/18=beta := by unfold beta; ring
    rwa [he] at hCos
  have h := mul_le_mul_of_nonneg_left hCos' radius_pos.le
  have h1 : radius*cos beta=1 := div_mul_cancel₀ _ cos_beta_pos.ne'
  rw [h1,Real.cos_sub,Real.cos_pi_div_six,Real.sin_pi_div_six] at h
  nlinarith only [h]

lemma vertex_left (i : Fin 9) : -(vertex i 0)≤nearX := by
  change -(radius*cos (vertexAngle i))≤nearX
  have hEq : vertexAngle i-π=((-13+4*(i.val:ℤ):ℤ):ℝ)*π/18 := by
    unfold vertexAngle
    push_cast
    ring
  have hCos := cos_le_of_reduced (reduced_x i)
  have hCos' : cos (vertexAngle i-π)≤cos (beta/2) := by
    rw [hEq]
    push_cast
    have he : π/18=beta/2 := by unfold beta; ring
    norm_num at hCos
    rwa [he] at hCos
  have h := mul_le_mul_of_nonneg_left hCos' radius_pos.le
  rw [Real.cos_sub_pi] at h
  have hu : radius*cos (beta/2)=nearX := by unfold radius nearX; ring
  rw [hu] at h
  nlinarith only [h]

lemma vertex_bottom (i : Fin 9) : -(vertex i 1)≤1 := by
  change -(radius*sin (vertexAngle i))≤1
  have hEq : vertexAngle i+π/2-2*π=((-22+4*(i.val:ℤ):ℤ):ℝ)*π/18 := by
    unfold vertexAngle
    push_cast
    ring
  have hCos := cos_le_of_reduced (reduced_y i)
  have hCos' : cos (vertexAngle i+π/2-2*π)≤cos beta := by
    rw [hEq]
    push_cast
    have he : (2:ℝ)*π/18=beta := by unfold beta; ring
    norm_num at hCos
    rwa [he] at hCos
  have h := mul_le_mul_of_nonneg_left hCos' radius_pos.le
  have h1 : radius*cos beta=1 := div_mul_cancel₀ _ cos_beta_pos.ne'
  rw [h1,Real.cos_sub_two_pi,Real.cos_add_pi_div_two] at h
  nlinarith only [h]

lemma convex_base_inner_bound (n : E2) (r : ℝ)
    (h : ∀i : Fin 9, inner ℝ n (vertex i) ≤ r) :
    ∀q∈nonagonBase, inner ℝ n q ≤ r := by
  have hc : Convex ℝ {q : E2 | inner ℝ n q≤r} :=
    (convex_Iic r).linear_preimage (innerSL ℝ n).toLinearMap
  have hs : Set.range vertex⊆{q | inner ℝ n q≤r} := by
    rintro _ ⟨i,rfl⟩
    exact h i
  exact convexHull_min hs hc

lemma nonagon_coord_bound {w : E2} (hw : w∈nonagonBase) (i : Fin 2) :
    |w i|≤radius := by
  have hSub : nonagonBase⊆Metric.closedBall (0:E2) radius := by
    apply convexHull_min _ (convex_closedBall (0:E2) radius)
    rintro _ ⟨j,rfl⟩
    simp [Metric.mem_closedBall,dist_zero_right,vertex_norm]
  have hr : ‖w‖≤radius := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hSub hw
  exact le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i) hr

lemma nearX_le_radius : nearX≤radius := by
  unfold nearX radius
  exact div_le_div_of_nonneg_right (Real.cos_le_one _) cos_beta_pos.le

lemma witness_ge_radius : radius≤witnessK := by
  have hR : radius≤(1065/1000:ℝ) := nonagon_radius_upper
  have hDen : 0<Real.sqrt 3/2+1/2 := by positivity
  have hCos0 : 0≤cos (beta/2) := by
    apply Real.cos_nonneg_of_mem_Icc
    unfold beta
    constructor <;> linarith [Real.pi_pos]
  have hNonneg : 0 ≤ (Real.sqrt 3/2)*(cos (beta/2)/cos beta) :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (div_nonneg hCos0 cos_beta_pos.le)
  apply le_trans hR
  unfold witnessK
  apply (le_div_iff₀ hDen).mpr
  nlinarith only [hNonneg,sqrt_three_bounds.2]

theorem nonagon_halfturn_witness :
    ∃ c : E2, translate nonagonBase c ⊆ square witnessK ∧
      halfTurn (translate nonagonBase c) ⊆ square witnessK ∧
      Disjoint (interior (translate nonagonBase c)) (interior (halfTurn (translate nonagonBase c))) := by
  let k := witnessK
  let c : E2 := !₂[-k+nearX,-k+1]
  have hk := witness_ge_radius
  have hRadius1 : 1≤radius := by
    unfold radius
    apply (le_div_iff₀ cos_beta_pos).mpr
    simpa only [one_mul] using Real.cos_le_one beta
  have hFit : translate nonagonBase c⊆square k := by
    rintro _ ⟨q,hq,rfl⟩ i
    have hL := convex_base_inner_bound (-coord 0) nearX
      (fun j => by rw [inner_neg_left,inner_coord]; exact vertex_left j) q hq
    have hD := convex_base_inner_bound (-coord 1) 1
      (fun j => by rw [inner_neg_left,inner_coord]; exact vertex_bottom j) q hq
    rw [inner_neg_left,inner_coord] at hL hD
    fin_cases i
    · change |(-k+nearX)+q 0|≤k
      have hh := (abs_le.mp (nonagon_coord_bound hq 0)).2
      exact abs_le.mpr ⟨by linarith only [hL],by linarith only [hh,hk,nearX_le_radius]⟩
    · change |(-k+1)+q 1|≤k
      have hh := (abs_le.mp (nonagon_coord_bound hq 1)).2
      exact abs_le.mpr ⟨by linarith only [hD],by linarith only [hh,hk,hRadius1]⟩
  have hOpp : halfTurn (translate nonagonBase c)⊆square k := by
    rintro _ ⟨q,hq,rfl⟩ i
    change |-(q i)|≤k
    simpa only [abs_neg] using hFit hq i
  have hK := div_mul_cancel₀ (1+(Real.sqrt 3/2)*(cos (beta/2)/cos beta)+1/2)
    (show Real.sqrt 3/2+1/2≠0 by positivity)
  change k*(Real.sqrt 3/2+1/2)=1+(Real.sqrt 3/2)*nearX+1/2 at hK
  have hCenter : inner ℝ diagonalNormal c=-1 := by
    rw [dot_two]
    change (Real.sqrt 3/2)*(-k+nearX)+(1/2:ℝ)*(-k+1)=-1
    nlinarith only [hK]
  have hNeg (u) (hu : u∈translate nonagonBase c) : inner ℝ diagonalNormal u≤0 := by
    obtain ⟨q,hq,rfl⟩ := hu
    rw [inner_add_right,hCenter]
    linarith only [convex_base_inner_bound diagonalNormal 1 vertex_normal q hq]
  have hPos (u) (hu : u∈halfTurn (translate nonagonBase c)) : 0 ≤ inner ℝ diagonalNormal u := by
    obtain ⟨q,hq,rfl⟩ := hu
    rw [inner_neg_right]
    exact neg_nonneg.mpr (hNeg q hq)
  have hn : diagonalNormal≠0 := by
    intro h
    have h' := congrArg (fun v : E2 => v 1) h
    change (1/2:ℝ)=0 at h'
    norm_num at h'
  exact ⟨c,hFit,hOpp,disjoint_interiors_of_opposite_halfspaces hn hNeg hPos⟩

/-- Genuine geometric upper bound for the least half-side of two copies
of the explicitly defined regular nine-vertex base. -/
theorem nonagon_K_upper {K : ℝ} (hK : MirrorLowerBound nonagonBase K) : K<1763/1000 := by
  obtain ⟨c,hFit,hOpp,hd⟩ := nonagon_halfturn_witness
  exact K_upper_from_candidate (hK witnessK c hFit hOpp hd)

#print axioms vertex_normal
#print axioms vertex_left
#print axioms vertex_bottom
#print axioms nonagon_halfturn_witness
#print axioms nonagon_K_upper

end P3Cyl8NNonagonPlacement15q

