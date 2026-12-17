import p3_cyl8n_facet_reduction_stage15t_1217_astra
import p3_cyl8n_nonagon_angles_stage15t_1217_astra
import p3_cyl8n_nonagon_capacity_stage15v_1217_astra

/-! CYL8N 15t: reduction of any oriented facet score to a single
folded angle, including signed-axis interchange and zero components. -/
namespace P3Cyl8NFacetFold15t
open Real Set Cyl8Planar P3Cyl8NRegularFacet15t P3Cyl8NCap15c

noncomputable def rot (θ : ℝ) (x : Plane) := orient (ray θ,1) x

private theorem rot_frame (θ : ℝ) : (ray θ,1)∈frames :=
  ⟨ray_mem_circle _,by simp⟩

private theorem rot_ray (θ φ : ℝ) : rot θ (ray φ)=ray (θ+φ) := by
  ext i
  fin_cases i <;> simp [rot,orient,ray,cos_add,sin_add]

private theorem pull_orient' (f : Frame) (hf : f∈frames) (x : Plane) :
    pull f (orient f x)=x := by
  have hu : (f.1 0)^2+(f.1 1)^2=1 := by
    have H : dot f.1 f.1=1 := hf.1
    simpa only [dot,Fin.sum_univ_two,pow_two] using H
  ext i
  fin_cases i
  · calc
      pull f (orient f x) 0 = ((f.1 0)^2+(f.1 1)^2)*x 0 := by simp [pull,orient]; ring
      _ = x 0 := by rw [hu,one_mul]
  · calc
      pull f (orient f x) 1 = f.2^2*((f.1 0)^2+(f.1 1)^2)*x 1 := by simp [pull,orient]; ring
      _ = x 1 := by rw [hu,frame_sq f hf,one_mul,one_mul]

private theorem pull_dot' (f : Frame) (hf : f∈frames) (x y : Plane) :
    dot (pull f x) (pull f y)=dot x y := by
  rw [←orient_dot f hf,orient_pull f hf,orient_pull f hf]

private theorem plane_ext' {x y : Plane} (h0 : x 0=y 0) (h1 : x 1=y 1) : x=y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private theorem sum_order (g : Fin 2→ℝ) {i j : Fin 2} (hij : i≠j) :
    (∑ k,g k)=g i+g j := by
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two,add_comm]

private noncomputable def negWall (v : Plane) (k : Fin 2) : Plane := axis k (-polarity (v k))

private theorem negWall_dot (v : Plane) (k : Fin 2) : dot v (negWall v k)= -|v k| := by
  rw [dot_comm,negWall,dot_axis]
  by_cases H : v k<0
  · simp [polarity,H,abs_of_neg H]
  · simp [polarity,H,abs_of_nonneg (le_of_not_gt H)]

private theorem negWall_unit (v : Plane) (k : Fin 2) : dot (negWall v k) (negWall v k)=1 := by
  dsimp only [negWall]
  rw [dot_axis]
  by_cases H : v k<0 <;> simp [axis,polarity,H]

private theorem negWall_orth (v : Plane) {i j : Fin 2} (hij : i≠j) :
    dot (negWall v i) (negWall v j)=0 := by
  dsimp only [negWall]
  rw [dot_axis]
  simp [axis,hij]

/-- A universal formula, valid for any regular order, any ortho-frame
and every oriented face normal. The sole remaining variable is t. -/
theorem facet_score_folds {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) {f : Frame} (hf : f∈frames) (j₀ : Fin m) :
    ∃ t∈Icc 0 (π/4), score (fun w=>h (pull f w)) (facetNormal m f j₀) =
      eta/cos t+(h (ray (3*π/4+t))+h (ray (5*π/4+t)))/2+
      tan t*(h (ray (3*π/4+t))-h (ray (5*π/4+t)))/2 := by
  let θ := normalAngle m j₀
  let v := facetNormal m f j₀
  obtain ⟨i,j,hij,hOrder⟩ : ∃ i j : Fin 2, i≠j ∧ |v j|≤|v i| := by
    rcases le_total |v 1| |v 0| with H|H
    · exact ⟨0,1,by decide,H⟩
    · exact ⟨1,0,by decide,H⟩
  let x := |v i|
  let y := |v j|
  have hx0 : 0≤x := abs_nonneg _
  have hy0 : 0≤y := abs_nonneg _
  have hxy : y≤x := hOrder
  have hNorm : x^2+y^2=1 := by
    have H : dot v v=1 := facetNormal_unit m hf j₀
    rw [dot,sum_order _ hij] at H
    change |v i|^2+|v j|^2=1
    rw [sq_abs,sq_abs,pow_two,pow_two]
    exact H
  have hx1 : x≤1 := (sq_le_sq₀ hx0 zero_le_one).1 (by nlinarith only [hNorm,sq_nonneg y])
  have hx : 0<x := by
    by_contra! H
    have hx' := le_antisymm H hx0
    have hy' := le_antisymm (hxy.trans H) hy0
    rw [hx',hy'] at hNorm
    norm_num at hNorm
  let φ := arccos x
  have hφ0 : 0≤φ := arccos_nonneg _
  have hφHi : φ≤π/4 := by
    apply arccos_le_pi_div_four.2
    apply (sq_le_sq₀ (by positivity) hx0).1
    have hSq := (sq_le_sq₀ hy0 hx0).2 hxy
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    nlinarith only [hSq,hh,hNorm]
  have hC : cos φ=x := cos_arccos (by linarith) hx1
  have hS : sin φ=y := by
    unfold φ
    rw [sin_arccos,show 1-x^2=y^2 by linarith only [hNorm],Real.sqrt_sq hy0]
  let d (k : Fin 2) := rot (-θ) (pull f (negWall v k))
  have hdDot (w z : Plane) : dot (rot (-θ) (pull f w)) (rot (-θ) (pull f z))=dot w z := by
    unfold rot
    rw [orient_dot _ (rot_frame _),pull_dot' f hf]
  have hdV : rot (-θ) (pull f v)=ray 0 := by
    change rot (-θ) (pull f (orient f (ray θ)))=ray 0
    rw [pull_orient' f hf,rot_ray,neg_add_cancel]
  have hd0 (k : Fin 2) : d k 0= -|v k| := by
    calc
      d k 0 = dot (ray 0) (d k) := by simp [dot_ray_entries]
      _ = dot v (negWall v k) := by rw [←hdV]; exact hdDot _ _
      _ = -|v k| := negWall_dot v k
  have hdJ : (d j 1)^2=x^2 := by
    have H : dot (d j) (d j)=1 := (hdDot _ _).trans (negWall_unit v j)
    simp only [dot,Fin.sum_univ_two,hd0] at H
    change (-y)*(-y)+d j 1*d j 1=1 at H
    nlinarith only [H,hNorm]
  have hOrth : x*y+d i 1*d j 1=0 := by
    have H : dot (d i) (d j)=0 := (hdDot _ _).trans (negWall_orth v hij)
    simp only [dot,Fin.sum_univ_two,hd0] at H
    change (-x)*(-y)+d i 1*d j 1=0 at H
    nlinarith only [H]
  let p := π-φ
  let q := 3*π/2-φ
  have hP0 : ray p 0= -x := by simp [p,ray,cos_pi_sub,hC]
  have hP1 : ray p 1=y := by simp [p,ray,sin_pi_sub,hS]
  have hQ0 : ray q 0= -y := by
    change cos (3*π/2-φ)= -y
    rw [show 3*π/2=π+π/2 by ring,cos_sub,cos_add,sin_add]
    simp [hS]
  have hQ1 : ray q 1= -x := by
    change sin (3*π/2-φ)= -x
    rw [show 3*π/2=π+π/2 by ring,sin_sub,cos_add,sin_add]
    simp [hC]
  have hPn0 : ray (-p) 0= -x := by
    change cos (-p)= -x
    rw [cos_neg]
    exact hP0
  have hPn1 : ray (-p) 1= -y := by
    change sin (-p)= -y
    rw [sin_neg]
    exact congrArg Neg.neg hP1
  have hQn0 : ray (-q) 0= -y := by
    change cos (-q)= -y
    rw [cos_neg]
    exact hQ0
  have hQn1 : ray (-q) 1=x := by
    change sin (-q)=x
    rw [sin_neg,show sin q= -x from hQ1,neg_neg]
  have hEither : (d i=ray p ∧ d j=ray q) ∨ (d i=ray (-p) ∧ d j=ray (-q)) := by
    have H := mul_eq_zero.mp (show (d j 1-x)*(d j 1+x)=0 by nlinarith only [hdJ])
    rcases H with H|H
    · have hj1 : d j 1=x := by linarith only [H]
      have hi1 : d i 1= -y := by
        rw [hj1] at hOrth
        have E := mul_eq_zero.mp (show x*(y+d i 1)=0 by nlinarith only [hOrth])
        linarith only [E.resolve_left hx.ne']
      exact Or.inr ⟨plane_ext' ((hd0 i).trans hPn0.symm) (hi1.trans hPn1.symm),
        plane_ext' ((hd0 j).trans hQn0.symm) (hj1.trans hQn1.symm)⟩
    · have hj1 : d j 1= -x := by linarith only [H]
      have hi1 : d i 1=y := by
        rw [hj1] at hOrth
        have E := mul_eq_zero.mp (show x*(y-d i 1)=0 by nlinarith only [hOrth])
        linarith only [E.resolve_left hx.ne']
      exact Or.inl ⟨plane_ext' ((hd0 i).trans hP0.symm) (hi1.trans hP1.symm),
        plane_ext' ((hd0 j).trans hQ0.symm) (hj1.trans hQ1.symm)⟩
  have hD (k : Fin 2) : h (d k)=h (pull f (negWall v k)) := by
    have hU : pull f (negWall v k)∈circle := by
      change dot (pull f (negWall v k)) (pull f (negWall v k))=1
      rw [pull_dot' f hf,negWall_unit]
    obtain ⟨ψ,hPsi⟩ := circle_parameter_exists hU
    have hShift : -θ+ψ=ψ+2*beta m*((-(j₀.val:ℤ)):ℝ) := by
      unfold θ normalAngle beta
      push_cast
      ring
    change h (rot (-θ) (pull f (negWall v k)))=h (pull f (negWall v k))
    rw [←hPsi,rot_ray,hShift]
    simpa only [Int.cast_neg] using support_ray_add_normal hm hs ψ (-(j₀.val:ℤ))
  have hW : h (pull f (negWall v i))=h (ray p) ∧ h (pull f (negWall v j))=h (ray q) := by
    rw [←hD i,←hD j]
    rcases hEither with ⟨hI,hJ⟩|⟨hI,hJ⟩
    · rw [hI,hJ]
      exact ⟨rfl,rfl⟩
    · rw [hI,hJ,support_ray_neg hm hs,support_ray_neg hm hs]
      exact ⟨rfl,rfl⟩
  have hN : h (pull f v)=1 := by
    change h (pull f (orient f (ray θ)))=1
    rw [pull_orient' f hf]
    exact support_facet_one hm hs j₀
  let t := π/4-φ
  have ht : t∈Icc 0 (π/4) := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  have hE : eta=√(2:ℝ)/2 := by
    unfold eta
    have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hp : 0<√(2:ℝ) := by positivity
    field_simp
    nlinarith only [H]
  have hxF : x=eta*(cos t+sin t) := by
    rw [←hC,show φ=π/4-t by dsimp [t]; ring,cos_sub,cos_pi_div_four,sin_pi_div_four,hE]
    ring
  have hyF : y=eta*(cos t-sin t) := by
    rw [←hS,show φ=π/4-t by dsimp [t]; ring,sin_sub,cos_pi_div_four,sin_pi_div_four,hE]
    ring
  have htC : 0<cos t := cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2,Real.pi_pos]⟩
  refine ⟨t,ht,?_⟩
  change score (fun w=>h (pull f w)) v=_
  unfold score weighted mass
  rw [sum_order _ hij,sum_order _ hij]
  change (h (pull f v) + (x*h (pull f (negWall v i)) + y*h (pull f (negWall v j))))/(x+y)=_
  rw [hN,hW.1,hW.2,
    show p=3*π/4+t by dsimp [p,t]; ring,show q=5*π/4+t by dsimp [q,t]; ring,
    hxF,hyF,tan_eq_sin_div_cos]
  have hEta0 : eta≠0 := by linarith [eta_ge]
  rw [show eta*(cos t+sin t)+eta*(cos t-sin t)=2*eta*cos t by ring]
  field_simp [htC.ne',hEta0]
  nlinarith only [eta_sq]

/-- Exact physical planar two-copy optimum of the regular nonagon,
including arbitrary rotations, independent reflections and translations. -/
theorem genuine_nonagon_K_eq_candidate {K : ℝ}
    (hK : P3Cyl8NLower15r.PlanarLeast P3Cyl8NNonagonModel15v.wallBase K) :
    K=P3Cyl8NNonagonK15q.paperK := by
  refine le_antisymm (P3Cyl8NNonagonAngles15t.genuine_nonagon_K_le_candidate hK) ?_
  have hBase : (regularWallPolygon 9).Nonempty := ⟨0,disc_one_subset_regular_wall 9 (by
    change dot (0:Plane) 0≤1^2
    simp [dot])⟩
  obtain ⟨h,hs⟩ := compact_support_exists (regular_wall_compact (by norm_num : 3≤9)) hBase
  exact regular_K_ge_of_facets hs hK (by
    intro f hf j
    obtain ⟨t,ht,H⟩ := facet_score_folds (m:=9) (by norm_num) hs hf j
    rw [H]
    exact (P3Cyl8NNonagonAngles15t.folded_nonagon_minimized hs).1 t ht)

theorem nonagon_planar_minimum_closed :
    P3Cyl8NLower15r.PlanarLeast P3Cyl8NNonagonModel15v.wallBase
      P3Cyl8NNonagonK15q.paperK := by
  obtain ⟨K,hK,_,_⟩ := P3Cyl8NNonagonSpec15v.exists_wallBase_K
  rwa [genuine_nonagon_K_eq_candidate hK] at hK

open PackLean.Formal PackLean.NS5L

/-- Actual unit-edge-base regular nonagonal prisms, now with the exact
closed trigonometric K rather than an abstract least planar half-side. -/
theorem physical_nonagon_closed_minimum_and_capacity {L : ℝ} (hL : 0<L)
    (hWL : regularWallW 9≤L/inr 9) (hT : L/inr 9≤PackLean.TS1.cyl8LongThreshold 1) :
    let K := P3Cyl8NNonagonK15q.paperK
    let s := inr 9 * P3Cyl8NExact15u.edge (L / inr 9) K
    (IsMinEdge (prism 9 L) cube 2 s ∧ IsMinEdgeRefl (prism 9 L) cube 2 s) ∧
    (∀ n : ℕ, (Fits (prism 9 L) cube n s ↔ n ≤ if L=inr 9*K then 4 else 2) ∧
     (FitsRefl (prism 9 L) cube n s ↔ n ≤ if L=inr 9*K then 4 else 2)) := by
  obtain ⟨K,hK,_,_,hp⟩ := P3Cyl8NNonagonCapacity15v.physical_nonagon_minimum_and_capacity
  simpa only [genuine_nonagon_K_eq_candidate hK] using hp L hL hWL hT

#print axioms nonagon_planar_minimum_closed
#print axioms physical_nonagon_closed_minimum_and_capacity
#print axioms facet_score_folds
#print axioms genuine_nonagon_K_eq_candidate
end P3Cyl8NFacetFold15t

