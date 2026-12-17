import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Scalar minimization for the `m ≡ 2 (mod 4)` rows of the P3 planar
    regular-polygon calculation. The comparison uses exact identities and
    monotonic cosine, with no derivative or sampling of the objective. -/
namespace P3Cyl8NEven15t

open Real Set

/-- A normalized signed first-arc score is minimized at its smallest cosine
    if the reciprocal part is dominated at that endpoint. -/
theorem first_arc_ratio_min {A B c c₀ : ℝ}
    (hc₀ : 0<c₀) (hcc : c₀≤c) (hB : 0≤B) (hA : A≤B*c₀^2) :
    A/c₀+B*c₀ ≤ A/c+B*c := by
  have hc : 0<c := hc₀.trans_le hcc
  have hprod : c₀^2 ≤ c*c₀ := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hcc hc₀.le
  have hA' : A≤B*(c*c₀) := hA.trans (mul_le_mul_of_nonneg_left hprod hB)
  have hd : A/(c*c₀)≤B := (div_le_iff₀ (mul_pos hc hc₀)).2 hA'
  have hEq : A/c+B*c-(A/c₀+B*c₀) = (c-c₀)*(B - A/(c*c₀)) := by
    field_simp [hc.ne',hc₀.ne']; ring
  linarith only [hEq,mul_nonneg (sub_nonneg.mpr hcc) (sub_nonneg.mpr hd)]

private theorem sin_product (h t : ℝ) :
    sin t * sin (t-2*h) = sin (t-h)^2 - sin h^2 := by
  let u := t-h
  calc
    _ = sin (u+h) * sin (u-h) := by
      rw [show u+h=t by dsimp only [u]; ring, show u-h=t-2*h by dsimp only [u]; ring]
    _ = sin u^2 - sin h^2 := by
      rw [sin_add u h,sin_sub u h]
      linear_combination sin u^2 * sin_sq_add_cos_sq h - sin h^2 * sin_sq_add_cos_sq u
    _ = _ := rfl

private theorem cos_gap (h t : ℝ) (hh : 0≤h) (hht : h≤t) (ht : t≤π/2) :
    sin (t-h)^2 ≤ 2 * (cos h - cos t) := by
  let a := (t+h)/2
  let b := (t-h)/2
  have ha₀ : 0≤a := by dsimp only [a]; linarith
  have hb₀ : 0≤b := by dsimp only [b]; linarith
  have ha₁ : a≤π/2 := by dsimp only [a]; linarith
  have hb₁ : b≤a := by dsimp only [a,b]; linarith
  have hbs : 0≤sin b := sin_nonneg_of_nonneg_of_le_pi hb₀ (by linarith [pi_pos])
  have hs : sin b≤sin a := monotoneOn_sin
    ⟨by linarith [pi_pos],hb₁.trans ha₁⟩ ⟨by linarith [pi_pos],ha₁⟩ hb₁
  have he₁ : cos h - cos t = 2*sin a*sin b := by
    rw [cos_sub_cos,show (h+t)/2=a by dsimp only [a]; ring,
      show (h-t)/2= -b by dsimp only [b]; ring,sin_neg]
    ring
  have he₂ : sin (t-h)=2*sin b*cos b := by
    rw [show t-h=2*b by dsimp only [b]; ring,sin_two_mul]
  rw [he₂,he₁]
  have hcos : cos b^2 ≤ 1 := by nlinarith only [sin_sq_add_cos_sq b,sq_nonneg (sin b)]
  nlinarith only [mul_le_mul_of_nonneg_left hcos (sq_nonneg (sin b)),
    mul_le_mul_of_nonneg_right hs hbs]

/-- The two possible orderings of the middle-arc wall supports differ
    only by the sign of the correction term. -/
noncomputable def middleCorrection (η R σ h t : ℝ) : ℝ :=
  (η+σ*R*sin h*sin t*sin (t-2*h))/cos t

/-- The reciprocal term and the signed cross term together are minimized
    at the first break, for both orderings. -/
theorem middle_correction_min {η R σ h t : ℝ}
    (hR : 0≤R) (hσ : σ=1 ∨ σ= -1)
    (hh : 0≤h) (hht : h≤t) (ht : t<π/2) (hη : 2*R*sin h≤η) :
    middleCorrection η R σ h h ≤ middleCorrection η R σ h t := by
  have hs : 0≤sin h := sin_nonneg_of_nonneg_of_le_pi hh (by linarith [pi_pos])
  have hc : 0<cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hht.trans_lt ht⟩
  have hct : 0<cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht⟩
  have hd : 0≤cos h-cos t := sub_nonneg.mpr
    (cos_le_cos_of_nonneg_of_le_pi hh (by linarith [pi_pos]) hht)
  have hg := cos_gap h t hh hht ht.le
  have hdif : (cos t*cos h)*(middleCorrection η R σ h t-middleCorrection η R σ h h)=
      (η-σ*R*sin h^3)*(cos h-cos t)+σ*R*sin h*cos h*sin (t-h)^2 := by
    unfold middleCorrection
    have hp := sin_product h t
    have hp0 : sin h*sin (h-2*h) = -sin h^2 := by
      rw [sin_product,sub_self,sin_zero]
      ring
    rw [show σ*R*sin h*sin t*sin (t-2*h)=σ*R*sin h*(sin t*sin (t-2*h)) by ring,hp,
      show σ*R*sin h*sin h*sin (h-2*h)=σ*R*sin h*(sin h*sin (h-2*h)) by ring,hp0]
    field_simp [hc.ne',hct.ne']; ring
  have hnon : 0 ≤ (η-σ*R*sin h^3)*(cos h-cos t)+σ*R*sin h*cos h*sin (t-h)^2 := by
    rcases hσ with rfl | rfl
    · have hsq : sin h^2≤1 := by nlinarith only [sin_sq_add_cos_sq h,sq_nonneg (cos h)]
      have hcube : sin h^3≤sin h := by nlinarith only [mul_le_mul_of_nonneg_left hsq hs]
      have hC : 0≤η-1*R*sin h^3 := by
        nlinarith only [hη,mul_le_mul_of_nonneg_left hcube hR,mul_nonneg hR hs]
      have hprod : 0≤1*R*sin h*cos h*sin (t-h)^2 := by positivity
      exact add_nonneg (mul_nonneg hC hd) hprod
    · have hT : R*sin h*cos h ≤ R*sin h := by
        simpa using mul_le_mul_of_nonneg_left (cos_le_one h) (mul_nonneg hR hs)
      have hp := mul_le_mul_of_nonneg_right hT (sq_nonneg (sin (t-h)))
      have hq := mul_le_mul_of_nonneg_left hg (mul_nonneg hR hs)
      have hr := mul_le_mul_of_nonneg_right hη hd
      have ha := mul_nonneg (mul_nonneg hR (pow_nonneg hs 3)) hd
      nlinarith only [hp,hq,hr,ha]
  have h := (nonneg_of_mul_nonneg_right (hdif.symm ▸ hnon) (mul_pos hct hc))
  linarith only [h]

/-- The remaining middle-arc term is no smaller than its value at the
    first break: the cosine of the centered angle only grows. -/
theorem middle_score_min {η R σ h t : ℝ} (hR : 0≤R) (hσ : σ=1 ∨ σ= -1)
    (hh : 0≤h) (hht : h≤t) (ht3 : t≤3*h) (ht : t<π/2) (hη : 2*R*sin h≤η) :
    middleCorrection η R σ h h + R*cos (h-2*h)*cos h ≤
      middleCorrection η R σ h t + R*cos (t-2*h)*cos h := by
  have hc : 0≤cos h := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hht.trans_lt ht⟩).le
  have hAng : |t-2*h|≤h := abs_le.2 ⟨by linarith,by linarith⟩
  have hw := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t-2*h)) (by linarith [pi_pos]) hAng
  rw [cos_abs] at hw
  have hy : cos (h-2*h)≤cos (t-2*h) := by rw [show h-2*h= -h by ring,cos_neg]; exact hw
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hR) hc
  linarith only [middle_correction_min hR hσ hh hht ht hη,hz]

/-- The first folded expression, after expanding its two sine/cosine
    wall supports. `σ=1` means the larger support belongs to the first wall. -/
noncomputable def firstScore (η R σ h t : ℝ) : ℝ :=
  (η+σ*R*sin h)/cos t+R*(cos h-σ*sin h)*cos t

/-- The first branch is controlled by the reciprocal comparison. -/
theorem first_score_min {η R σ h t : ℝ} (ht₀ : 0≤t) (hth : t≤h) (hh : h<π/2)
    (hB : 0≤R*(cos h-σ*sin h))
    (hA : η+σ*R*sin h≤R*(cos h-σ*sin h)*cos h^2) :
    firstScore η R σ h h ≤ firstScore η R σ h t := by
  have hh₀ := ht₀.trans hth
  have hc : 0<cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hh⟩
  have hc' := cos_le_cos_of_nonneg_of_le_pi ht₀ (by linarith [pi_pos]) hth
  exact first_arc_ratio_min hc hc' hB hA

theorem middle_matches_first {η R σ h : ℝ} (hc : 0<cos h) :
    middleCorrection η R (-σ) h h+R*cos (h-2*h)*cos h=firstScore η R σ h h := by
  have hs := sin_sq_add_cos_sq h
  have h2 : h-2*h= -h := by ring
  unfold middleCorrection firstScore
  rw [h2,sin_neg,cos_neg]
  field_simp [hc.ne']
  linear_combination (σ*R*sin h) * hs

/-- At the first break, the scalar expression equals the paper's
    value after writing `α=±h`. -/
theorem first_score_break_value {η R σ h : ℝ} (hc : 0<cos h) :
    firstScore η R σ h h=η/cos h+R*(cos h^2+σ*sin h^3/cos h) := by
  have hs := sin_sq_add_cos_sq h
  unfold firstScore
  field_simp [hc.ne']
  linear_combination -(σ*R*sin h) * hs

/-- The two base supports are at most R, so the score at the first
    break is at most the unweighted upper estimate `η sec h+R`. -/
theorem break_score_le {η R σ h : ℝ}
    (hR : 0≤R) (hσ : σ=1 ∨ σ= -1)
    (hc : 0<cos h) (hs : 0≤sin h) (hsc : sin h≤cos h) :
    firstScore η R σ h h≤η/cos h+R := by
  rw [first_score_break_value hc]
  have hx : sin h^3/cos h≤sin h^2 := (div_le_iff₀ hc).2
    (by nlinarith only [mul_le_mul_of_nonneg_right hsc (sq_nonneg (sin h))])
  have hy : σ*sin h^3/cos h ≤ sin h^2 := by
    rcases hσ with rfl | rfl
    · simpa only [one_mul] using hx
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg hs 3)) hc.le) (sq_nonneg _)
  have hs2 := sin_sq_add_cos_sq h
  nlinarith only [mul_le_mul_of_nonneg_left hy hR,congrArg (fun z : ℝ => R*z) hs2]

/-- The tail lower bound (each wall support at least one) is already
    no less than the candidate at the first break. -/
theorem tail_score_min {η R σ h t : ℝ}
    (hR : 0≤R) (hσ : σ=1 ∨ σ= -1)
    (hh : 0≤h) (ht₀ : 3*h≤t) (ht : t≤π/4) (hη : 1≤2*η)
    (hRdef : R*cos (2*h)=1) (hsc : sin h≤cos h) :
    firstScore η R σ h h ≤ 1+η/cos t := by
  have hs : 0≤sin h := sin_nonneg_of_nonneg_of_le_pi hh (by linarith [pi_pos])
  have hc : 0<cos h := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos])
  have hc₃ : 0<cos (3*h) := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos])
  have hcT : 0<cos t := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos])
  have hc3le : cos (3*h)≤cos (2*h) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hcTle : cos t≤cos (3*h) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) ht₀
  have hR' : R≤1/cos (3*h) := (le_div_iff₀ hc₃).2
    ((mul_le_mul_of_nonneg_left hc3le hR).trans_eq hRdef)
  have hRc : R=1+2*R*sin h^2 := by
    rw [cos_two_mul'] at hRdef
    nlinarith only [hRdef,congrArg (fun z : ℝ => R*z) (sin_sq_add_cos_sq h)]
  have hcosGap : cos h-cos (3*h) = 4*sin h^2*cos h := by
    rw [show 3*h=h+2*h by ring,cos_add,cos_two_mul',sin_two_mul]
    linear_combination -(cos h) * sin_sq_add_cos_sq h
  have hSecGap : η/cos (3*h)-η/cos h = 4*η*sin h^2/cos (3*h) := by
    field_simp [hc.ne',hc₃.ne']
    linear_combination η*hcosGap
  have hx : 2*R*sin h^2≤4*η*sin h^2/cos (3*h) := by
    have hz := mul_le_mul_of_nonneg_right hη (show 0≤1/cos (3*h) by positivity)
    have ha : R≤2*η*(1/cos (3*h)) := hR'.trans (by simpa only [one_mul] using hz)
    calc
      _ ≤ 2*(2*η*(1/cos (3*h)))*sin h^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (sin h))]
      _ = _ := by ring
  have hMono : η/cos (3*h)≤η/cos t := by
    apply div_le_div_of_nonneg_left (by linarith only [hη]) hcT hcTle
  have hg := break_score_le (η := η) hR hσ hc hs hsc
  linarith only [hg,hx,hMono,hSecGap,hRc]

/-- Complete comparison on the folded interval. The three branch
    descriptions must be supplied by the planar directional-support step. -/
theorem folded_even_min {η R σ h : ℝ} (k : ℝ → ℝ)
    (hR : 0≤R) (hσ : σ=1 ∨ σ= -1)
    (hh : 0≤h) (hh3 : 3*h≤π/4) (hη : 1≤2*η)
    (hRdef : R*cos (2*h)=1) (hsc : sin h≤cos h)
    (hη2 : 2*R*sin h≤η)
    (hB : 0≤R*(cos h-σ*sin h))
    (hA : η+σ*R*sin h≤R*(cos h-σ*sin h)*cos h^2)
    (h₁ : ∀ t, 0≤t → t≤h → k t=firstScore η R σ h t)
    (h₂ : ∀ t, h≤t → t≤3*h →
      k t=middleCorrection η R (-σ) h t+R*cos (t-2*h)*cos h)
    (h₃ : ∀ t, 3*h≤t → t≤π/4 → 1+η/cos t≤k t) :
    ∀ t, 0≤t → t≤π/4 → k h≤k t := by
  have hc : 0<cos h := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos])
  have hσ' : -σ=1 ∨ -σ= -1 := by rcases hσ with rfl | rfl <;> norm_num
  intro t ht₀ ht
  rw [h₁ h hh le_rfl]
  by_cases hEarly : t≤h
  · rw [h₁ t ht₀ hEarly]
    exact first_score_min ht₀ hEarly (by linarith [pi_pos]) hB hA
  · by_cases ht3 : t≤3*h
    · have hht := (lt_of_not_ge hEarly).le
      rw [h₂ t hht ht3,←middle_matches_first hc]
      exact middle_score_min hR hσ' hh hht ht3 (by linarith [pi_pos]) hη2
    · have h3t := (lt_of_not_ge ht3).le
      exact (tail_score_min hR hσ hh h3t ht hη hRdef hsc).trans (h₃ t h3t ht)

#print axioms first_arc_ratio_min
#print axioms middle_correction_min
#print axioms middle_score_min
#print axioms tail_score_min
#print axioms folded_even_min

end P3Cyl8NEven15t
