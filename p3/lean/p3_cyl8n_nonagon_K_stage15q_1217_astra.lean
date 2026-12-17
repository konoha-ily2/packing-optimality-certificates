import p3_cyl8n_cap_15c_astra

/-! P3 §8.6: exact certified numerical upper bound at the nominated
nonagon orientation. No floating point or decimal-angle approximation. -/

open Real P3Cyl8NCap15c

namespace P3Cyl8NNonagonK15q

noncomputable def beta : ℝ := π/9
noncomputable def tilt : ℝ := π/12
noncomputable def alpha : ℝ := π/36

/-- Square half-side candidate at the side normal π/6. -/
noncomputable def witnessK : ℝ :=
  (1 + (Real.sqrt 3 / 2)*(cos (beta/2)/cos beta)+1/2)/(Real.sqrt 3/2+1/2)

/-- The §8.6 value of the paper's equation for the nominated angle. -/
noncomputable def paperK : ℝ :=
  eta/cos tilt + (cos tilt*cos alpha+tan tilt*sin tilt*sin alpha)/cos beta

lemma cubic_strict {u v : ℝ} (hu : 9/10≤u) (huv : u<v) :
    4*u^3-3*u < 4*v^3-3*v := by
  have hu0 : 0≤u := by linarith
  have hv0 : 0≤v := by linarith
  have hSq : (81/100:ℝ)≤u^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hu) (show 0≤u+(9/10:ℝ) by linarith)
    nlinarith only [h]
  have hCoeff : 0 < 4*(v^2+u*v+u^2)-3 := by
    nlinarith only [hSq,mul_nonneg hu0 hv0,sq_nonneg v]
  have h := mul_pos (sub_pos.mpr huv) hCoeff
  nlinarith only [h]

/-- Cos(20°) certified by the triple-angle polynomial and monotonicity. -/
theorem cos_beta_bounds : (93969/100000:ℝ)≤cos beta ∧ cos beta≤9397/10000 := by
  have hb0 : 0≤beta := by unfold beta; positivity
  have hb1 : beta≤4/9 := by unfold beta; linarith [Real.pi_le_four]
  have hbSq : beta^2≤(4/9:ℝ)^2 := (sq_le_sq₀ hb0 (by norm_num)).mpr hb1
  have hC0 : (9/10:ℝ)≤cos beta := by
    nlinarith only [hbSq,Real.one_sub_sq_div_two_le_cos (x:=beta)]
  have eq := Real.cos_three_mul beta
  rw [show 3*beta=π/3 by unfold beta; ring, Real.cos_pi_div_three] at eq
  constructor
  · by_contra! h
    have hh := cubic_strict hC0 h
    norm_num at hh
    linarith only [eq,hh]
  · by_contra! h
    have hh := cubic_strict (by norm_num : (9/10:ℝ)≤9397/10000) h
    norm_num at hh
    linarith only [eq,hh]

theorem cos_beta_half_upper : cos (beta/2)≤(98481/100000:ℝ) := by
  have h := Real.cos_two_mul (beta/2)
  rw [show 2*(beta/2)=beta by ring] at h
  have hSq : (cos (beta/2))^2≤(98481/100000:ℝ)^2 := by
    nlinarith only [h,cos_beta_bounds.2]
  exact le_of_sq_le_sq hSq (by norm_num)

theorem sqrt_three_bounds : (173205/100000:ℝ)≤Real.sqrt 3 ∧
    Real.sqrt 3≤173206/100000 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num

theorem nonagon_radius_upper : 1/cos beta ≤ (1065/1000:ℝ) := by
  have hb : 0<cos beta := lt_of_lt_of_le (by norm_num) cos_beta_bounds.1
  apply (div_le_iff₀ hb).mpr
  nlinarith only [cos_beta_bounds.1]

/-- Certified upper bound for the actual nominated formula. -/
theorem witnessK_upper : witnessK < (8813/5000:ℝ) := by
  have hb : 0<cos beta := lt_of_lt_of_le (by norm_num) cos_beta_bounds.1
  have hnum0 : 0≤cos (beta/2) := by
    have h' : 0≤beta/2 := by unfold beta; positivity
    have h'' : beta/2≤π/2 := by unfold beta; linarith [Real.pi_pos]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],h''⟩
  have hR : cos (beta/2)/cos beta ≤ (98481/100000:ℝ)/(93969/100000) :=
    div_le_div₀ (by norm_num) cos_beta_half_upper (by norm_num) cos_beta_bounds.1
  have hSlo : (866025/1000000:ℝ)≤Real.sqrt 3/2 := by linarith only [sqrt_three_bounds.1]
  have hShi : Real.sqrt 3/2≤(86603/100000:ℝ) := by linarith only [sqrt_three_bounds.2]
  have hProduct : (Real.sqrt 3/2)*(cos (beta/2)/cos beta) ≤
      (86603/100000:ℝ)*((98481/100000:ℝ)/(93969/100000)) :=
    mul_le_mul hShi hR (div_nonneg hnum0 hb.le) (by norm_num)
  unfold witnessK
  apply (div_lt_iff₀ (by linarith only [hSlo] : 0<Real.sqrt 3/2+1/2)).mpr
  nlinarith only [hSlo,hProduct]

lemma eta_eq_sqrt : eta = Real.sqrt 2 / 2 := by
  unfold eta
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hp : 0<Real.sqrt 2 := by positivity
  apply (div_eq_iff hp.ne').mpr
  nlinarith only [hs]

/-- Algebraic agreement with the manuscript's expression. -/
theorem witnessK_eq_paperK : witnessK=paperK := by
  have hC : 0<cos tilt := by
    unfold tilt
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hB : 0<cos beta := lt_of_lt_of_le (by norm_num) cos_beta_bounds.1
  have hE : 0<eta := by linarith [eta_ge]
  have hDen : 0<Real.sqrt 3/2+1/2 := by positivity
  have hc : Real.sqrt 3/2 = eta*(cos tilt+sin tilt) := by
    have h := Real.cos_sub (π/4) tilt
    rw [show π/4-tilt=π/6 by unfold tilt; ring, Real.cos_pi_div_six,
      Real.cos_pi_div_four, Real.sin_pi_div_four, ←eta_eq_sqrt] at h
    linarith only [h]
  have hs : (1/2:ℝ)=eta*(cos tilt-sin tilt) := by
    have h := Real.sin_sub (π/4) tilt
    rw [show π/4-tilt=π/6 by unfold tilt; ring, Real.sin_pi_div_six,
      Real.cos_pi_div_four, Real.sin_pi_div_four, ←eta_eq_sqrt] at h
    linarith only [h]
  have hcb : cos (beta/2)=cos tilt*cos alpha+sin tilt*sin alpha := by
    rw [show beta/2=tilt-alpha by unfold beta tilt alpha; ring,Real.cos_sub]
  have hcb' : cos beta=cos tilt*cos alpha-sin tilt*sin alpha := by
    rw [show beta=tilt+alpha by unfold beta tilt alpha; ring,Real.cos_add]
  have hDenEq : Real.sqrt 3/2+1/2=2*eta*cos tilt := by rw [hc,hs]; ring
  have hConst : (1:ℝ)/(Real.sqrt 3/2+1/2)=eta/cos tilt := by
    rw [hDenEq]
    apply (div_eq_div_iff (by positivity : 2*eta*cos tilt≠0) hC.ne').mpr
    have h := congrArg (fun q : ℝ => (2*cos tilt)*q) eta_sq
    nlinarith only [h]
  have hProjection :
      ((Real.sqrt 3/2)*cos (beta/2)+(1/2:ℝ)*cos beta)/(Real.sqrt 3/2+1/2) =
        cos tilt*cos alpha+tan tilt*sin tilt*sin alpha := by
    rw [Real.tan_eq_sin_div_cos, hDenEq]
    apply (div_eq_iff (by positivity : 2*eta*cos tilt≠0)).mpr
    rw [hc,hs,hcb,hcb']
    field_simp [hC.ne']; ring
  calc
    witnessK = 1/(Real.sqrt 3/2+1/2) +
        (((Real.sqrt 3/2)*cos (beta/2)+(1/2:ℝ)*cos beta)/(Real.sqrt 3/2+1/2))/cos beta := by
          unfold witnessK
          field_simp [hDen.ne',hB.ne']; ring
    _ = paperK := by rw [hConst,hProjection]; rfl

theorem paperK_strict_upper : paperK < (1763/1000:ℝ) := by
  rw [←witnessK_eq_paperK]
  exact lt_trans witnessK_upper (by norm_num)

/-- From a comparison with the nominated candidate (e.g. the least score
theorem), the upper bound used by the nonagon CAP/SIDE modules follows. -/
theorem K_upper_from_candidate {K : ℝ} (h : K≤witnessK) : K<1763/1000 :=
  lt_of_le_of_lt h (lt_trans witnessK_upper (by norm_num))

#print axioms cos_beta_bounds
#print axioms nonagon_radius_upper
#print axioms witnessK_upper
#print axioms witnessK_eq_paperK
#print axioms paperK_strict_upper
#print axioms K_upper_from_candidate

end P3Cyl8NNonagonK15q

