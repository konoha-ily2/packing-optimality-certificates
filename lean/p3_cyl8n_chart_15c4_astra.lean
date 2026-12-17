import p3_cyl8n_planar_15c3_astra

/-! Coordinate-chart application of the P3 cap estimate. Rotation sorting
and construction of the installed planar image are a separate interface. -/

open scoped RealInnerProductSpace
open Set
open P3Cyl8NSupport15c P3Cyl8NPlanar15c

namespace P3Cyl8NChart15c

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def axis (x p : ℝ) (e : E2) : E3 :=
  !₂[x,p*e 0,p*e 1]

noncomputable def chart (x p : ℝ) (e : E2) (w : E2) : E3 :=
  !₂[inner ℝ (p•(-e)) w,inner ℝ (transverseRow x e 0) w,inner ℝ (transverseRow x e 1) w]

lemma unit_coord_sum {e : E2} (he : ‖e‖=1) : (e 0)^2+(e 1)^2=1 := by
  have h := congrArg (fun a : ℝ => a^2) he
  simpa only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow] using h

lemma dot_two (e w : E2) : inner ℝ e w=e 0*w 0+e 1*w 1 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]

lemma inner_front (p : ℝ) (e w : E2) :
    inner ℝ (p•(-e)) w = -p*inner ℝ e w := by
  rw [real_inner_smul_left,inner_neg_left,neg_mul,mul_neg]

lemma inner_transverse (x : ℝ) (e w : E2) (i : Fin 2) :
    inner ℝ (transverseRow x e i) w=w i-((1-x)*e i)*inner ℝ e w := by
  rw [transverseRow,inner_sub_left,inner_coord,real_inner_smul_left]

theorem chart_norm_sq {x p : ℝ} (hxp : x^2+p^2=1)
    {e : E2} (he : ‖e‖=1) (w : E2) : ‖chart x p e w‖^2=‖w‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two]
  change (inner ℝ (p•(-e)) w)^2+(inner ℝ (transverseRow x e 0) w)^2+
    (inner ℝ (transverseRow x e 1) w)^2=(w 0)^2+(w 1)^2
  rw [inner_front,inner_transverse,inner_transverse]
  let d := inner ℝ e w
  change (-p*d)^2+(w 0-((1-x)*e 0)*d)^2+(w 1-((1-x)*e 1)*d)^2 = _
  have hE := congrArg (fun u : ℝ => (1-x)^2*d^2*u) (unit_coord_sum he)
  have hX := congrArg (fun u : ℝ => d^2*u) hxp
  have hD := congrArg (fun u : ℝ => 2*(1-x)*d*u) (dot_two e w)
  nlinarith only [hE,hX,hD]

theorem chart_perpendicular {x p : ℝ} {e : E2} (he : ‖e‖=1) (w : E2) :
    inner ℝ (axis x p e) (chart x p e w)=0 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply]
  change x*inner ℝ (p•(-e)) w + (p*e 0)*inner ℝ (transverseRow x e 0) w+
    (p*e 1)*inner ℝ (transverseRow x e 1) w=0
  rw [inner_front,inner_transverse,inner_transverse]
  let d := inner ℝ e w
  have hE := congrArg (fun u : ℝ => p*(1-x)*d*u) (unit_coord_sum he)
  have hD := congrArg (fun u : ℝ => p*u) (dot_two e w)
  nlinarith only [hE,hD]

theorem transverse_row_norm_sq {x p : ℝ} (hxp : x^2+p^2=1)
    {e : E2} (he : ‖e‖=1) (i : Fin 2) :
    ‖transverseRow x e i‖^2=1-(p*e i)^2 := by
  have hA : inner ℝ (coord i) (coord i)=1 := by
    rw [real_inner_self_eq_norm_mul_norm,coord_norm_eq,one_mul]
  have hB : inner ℝ (coord i) e=e i := inner_coord i e
  have hC : inner ℝ e (coord i)=e i := by rw [real_inner_comm,hB]
  have hD : inner ℝ e e=1 := by rw [real_inner_self_eq_norm_mul_norm,he,one_mul]
  rw [pow_two,← real_inner_self_eq_norm_mul_norm]
  unfold transverseRow
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hA,hB,hC,hD]
  have h := congrArg (fun q : ℝ => (e i)^2*q) hxp
  nlinarith only [h]

theorem transverse_row_norm {x p : ℝ} (hxp : x^2+p^2=1)
    {e : E2} (he : ‖e‖=1) (i : Fin 2) :
    Real.sqrt (1-(p*e i)^2)=‖transverseRow x e i‖ := by
  rw [←transverse_row_norm_sq hxp he i,Real.sqrt_sq (norm_nonneg _)]

/-- Wall containment for every point of the upper base in the explicit
normalized chart implies the cap bound. The lower planar premise is a
bound on packings by geometric half-turn pairs, not a numerical support premise. -/
theorem cap_in_axis_chart {P : Set E2}
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    {K R x p : ℝ} (hK : MirrorLowerBound P K)
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 174/100) (hR : R ≤ K)
    (hp : 0 ≤ p) (hx : x ≤ 1) (hxp : x^2+p^2=1)
    (e : E2) (he : ‖e‖=1) (he1 : 0 ≤ e 1) (he10 : e 1 ≤ e 0)
    (hx0 : p*e 0 ≤ x) (c : E3)
    (hFit : ∀ w∈P, ∀ i : Fin 3, c i+(K/2)*(axis x p e) i+(chart x p e w) i ≤ R) :
    inner ℝ (axis x p e) c ≤ K/2 ∧
      ((R<K ∨ x<1) → inner ℝ (axis x p e) c<K/2) := by
  have he0 : 0 ≤ e 0 := le_trans he1 he10
  have hne : P.Nonempty := ⟨0,hBall 0 (by simp)⟩
  have hpsum : (p*e 0)^2+(p*e 1)^2=p^2 := by
    have h := congrArg (fun t : ℝ => p^2*t) (unit_coord_sum he)
    nlinarith only [h]
  have hunit : x^2+(p*e 0)^2+(p*e 1)^2=1 := by linarith only [hpsum,hxp]
  have hyz := mul_le_mul_of_nonneg_left he10 hp
  have hz := mul_nonneg hp he1
  let U := support P (p•(-e))
  let V := support P (transverseRow x e 0)
  let W := support P (transverseRow x e 1)
  have hw0 : c 0 ≤ R-K*x/2-U := by
    have h : U ≤ R-c 0-(K/2)*x := by
      apply support_le hne
      intro w hw
      have h' : c 0+(K/2)*x+inner ℝ (p•(-e)) w ≤ R := hFit w hw 0
      linarith only [h']
    linarith only [h]
  have hw1 : c 1 ≤ R-K*(p*e 0)/2-V := by
    have h : V ≤ R-c 1-(K/2)*(p*e 0) := by
      apply support_le hne
      intro w hw
      have h' : c 1+(K/2)*(p*e 0)+inner ℝ (transverseRow x e 0) w ≤ R := hFit w hw 1
      linarith only [h']
    linarith only [h]
  have hw2 : c 2 ≤ R-K*(p*e 1)/2-W := by
    have h : W ≤ R-c 2-(K/2)*(p*e 1) := by
      apply support_le hne
      intro w hw
      have h' : c 2+(K/2)*(p*e 1)+inner ℝ (transverseRow x e 1) w ≤ R := hFit w hw 2
      linarith only [h']
    linarith only [h]
  have hU : Real.sqrt (1-x^2) ≤ U := by
    rw [show 1-x^2=p^2 by linarith,Real.sqrt_sq hp]
    have h' := norm_le_support_unit_ball hP hBall (p•(-e))
    simpa only [norm_smul,norm_neg,he,Real.norm_eq_abs,abs_of_nonneg hp,mul_one,U] using h'
  have hV : Real.sqrt (1-(p*e 0)^2) ≤ V := by
    rw [transverse_row_norm hxp he 0]
    exact norm_le_support_unit_ball hP hBall _
  have hW : Real.sqrt (1-(p*e 1)^2) ≤ W := by
    rw [transverse_row_norm hxp he 1]
    exact norm_le_support_unit_ball hP hBall _
  have hSmall (hs : (p*e 0)^2+(p*e 1)^2≤(57/100:ℝ)^2) :
      P3Cyl8NCap15c.LowTiltSupports K x (p*e 0) (p*e 1) U V W := by
    have hp' : p≤57/100 := by
      rw [hpsum] at hs
      by_contra! hh
      have h := mul_pos (sub_pos.mpr hh) (show 0 < p+(57/100:ℝ) by linarith)
      nlinarith only [h,hs]
    exact low_tilt_supports_from_mirror hP hBall hK hp hp' hx e he he0 he1
  have hResult := P3Cyl8NCap15c.one_sided_cap hKlo hKhi hR hz hyz hx0 hunit
    hw0 hw1 hw2 hU hV hW hSmall
  have hAve : inner ℝ (axis x p e) c=x*c 0+(p*e 0)*c 1+(p*e 1)*c 2 := by
    simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply] <;> rfl
  rwa [hAve]

#print axioms chart_norm_sq
#print axioms chart_perpendicular
#print axioms transverse_row_norm
#print axioms cap_in_axis_chart

end P3Cyl8NChart15c

