import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! CYL8N 15t-odd: the folded trigonometric minimax, independently of normal indexing. -/
namespace P3Cyl8NOddScalar15t
open Real Set

noncomputable def first (η R α t : ℝ) : ℝ :=
  η / cos t + R * (cos t * cos α + tan t * sin t * sin α)

private theorem first_eq {η R α t : ℝ} (hc : cos t ≠ 0) :
    first η R α t = (η + R*sin α)/cos t + R*(cos α - sin α)*cos t := by
  unfold first
  rw [tan_eq_sin_div_cos]
  field_simp
  linear_combination (R*sin α) * (Real.sin_sq_add_cos_sq t)

private theorem lower_endpoint {A B c c₀ : ℝ}
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hB : 0 ≤ B) (hA : A ≤ B*c₀*c₀) :
    A/c₀+B*c₀ ≤ A/c+B*c := by
  have hcpos := hc₀.trans_le hc
  have hAB : A ≤ B*c*c₀ := hA.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc hB) hc₀.le)
  have hineq : A/(c*c₀) ≤ B := (div_le_iff₀ (mul_pos hcpos hc₀)).2 (by simpa only [mul_assoc] using hAB)
  have H := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hineq)
  have hEq : A/c+B*c-(A/c₀+B*c₀) = (c-c₀)*(B - A/(c*c₀)) := by
    field_simp [hc₀.ne',hcpos.ne']; ring
  linarith only [H,hEq]

private theorem upper_endpoint {A B c : ℝ}
    (hc₀ : 0 < c) (hc : c ≤ 1) (hA : 0 ≤ A) (hBA : B ≤ A) :
    A+B ≤ A/c+B*c := by
  have hh : A ≤ A/c := (le_div_iff₀ hc₀).2
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hA)
  have H := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (hBA.trans hh))
  have hEq : A/c+B*c-(A+B) = (1-c)*(A/c-B) := by
    field_simp [hc₀.ne']; ring
  linarith only [H,hEq]

/-- Usual first chamber: the break a gives the minimum. -/
theorem first_min_at_break {η R α a t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) (ha : a < π/2)
    (hB : 0 ≤ R*(cos α - sin α))
    (hG : η+R*sin α ≤ R*(cos α - sin α)*cos a*cos a) :
    first η R α a ≤ first η R α t := by
  have ha0 := ht.trans hta
  have hca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ha⟩
  have hct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hta.trans_lt ha⟩
  rw [first_eq hca.ne',first_eq hct.ne']
  exact lower_endpoint hca (cos_le_cos_of_nonneg_of_le_pi ht (by linarith [pi_pos]) hta) hB hG

/-- Exceptional first chamber: if the scalar sign reverses already at
zero, the minimum is at zero (the m=11 branch). -/
theorem first_min_at_zero {η R α t : ℝ} (ht : 0 ≤ t) (htπ : t < π/2)
    (hA : 0 ≤ η+R*sin α) (hG : R*(cos α - sin α) ≤ η+R*sin α) :
    first η R α 0 ≤ first η R α t := by
  have hct : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],htπ⟩
  rw [first_eq (by simp),first_eq hct.ne',cos_zero,div_one,mul_one]
  exact upper_endpoint hct (cos_le_one _) hA hG

private theorem abs_mul_cos_le {u v : ℝ} : |u*cos v| ≤ |u| := by
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one v) (abs_nonneg u)

private theorem sin_ge_nine_tenths {t : ℝ} (ht : 0 ≤ t) (hhi : t ≤ 3/4) :
    (9/10:ℝ)*t ≤ sin t := by
  have h2 := (sq_le_sq₀ ht (by norm_num : (0:ℝ) ≤ 3/4)).2 hhi
  have h3 := mul_le_mul_of_nonneg_left h2 ht
  nlinarith only [h3,ht,Real.sin_ge_sub_cube ht]

noncomputable def midExtra (η R a b σ t : ℝ) : ℝ :=
  η/cos t+σ*(R*sin a)*(tan t*sin (t-b))

private theorem midExtra_deriv (η R a b σ t : ℝ) (hc : cos t ≠ 0) :
    HasDerivAt (midExtra η R a b σ)
    ((η*sin t + σ*(R*sin a)*(sin (t-b)+sin t*cos t*cos (t-b))) / (cos t)^2) t := by
  have hS := (Real.hasDerivAt_sin (t-b)).comp t ((hasDerivAt_id t).sub_const b)
  have hT := (Real.hasDerivAt_tan hc).mul hS
  have hH := ((hasDerivAt_const t η).div (Real.hasDerivAt_cos t) hc).add
    (hT.const_mul (σ*(R*sin a)))
  convert hH using 1
  · rfl
  · simp only [Function.comp_def,id_eq,mul_one,zero_mul,
      tan_eq_sin_div_cos]
    field_simp [hc]
    ring

/-- Both signs in the middle chamber are handled at once. -/
theorem middle_extra_monotone {η R a b σ : ℝ} (hη : 0 ≤ η) (hR : 0 ≤ R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hEnd : 2*b-a ≤ 3/4) (hσ : |σ| ≤ 1)
    (hBudget : R*b ≤ (9/10:ℝ)*η) :
    MonotoneOn (midExtra η R a b σ) (Icc a (2*b-a)) := by
  have hcos (t : ℝ) (ht : t∈Icc a (2*b-a)) : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2,Real.pi_gt_three]⟩
  have hDeriv (t : ℝ) (ht : t∈Icc a (2*b-a)) :=
    midExtra_deriv η R a b σ t (hcos t ht).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t ht => (hDeriv t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht'
    have ht : t∈Icc a (2*b-a) := interior_subset ht'
    rw [(hDeriv t ht).deriv]
    apply div_nonneg _ (sq_nonneg _)
    have ht0 : 0 ≤ t := ha.trans ht.1
    have htHi := ht.2.trans hEnd
    have hsna : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_gt_three])
    have hsnt : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_gt_three])
    have hBr : |sin (t-b)+sin t*cos t*cos (t-b)| ≤ b-a+t := by
      have hA1 : |sin (t-b)| ≤ b-a := (abs_sin_le_abs).trans
        (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      have hA2 : |sin t*cos t*cos (t-b)| ≤ t :=
        abs_mul_cos_le.trans (abs_mul_cos_le.trans (by rw [abs_of_nonneg hsnt]; exact sin_le ht0))
      exact (abs_add_le _ _).trans (add_le_add hA1 hA2)
    have hP : |σ*(R*sin a)*(sin (t-b)+sin t*cos t*cos (t-b))| ≤ R*b*t := by
      rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg hR hsna)]
      have hN : 0 ≤ b-a+t := by linarith
      have h1 := mul_le_mul_of_nonneg_right hσ (mul_nonneg hR hsna)
      rw [one_mul] at h1
      have h2 := mul_le_mul h1 hBr (abs_nonneg _) (mul_nonneg hR hsna)
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sin_le ha) hR) hN
      have h4 : a*(b-a+t) ≤ b*t := by nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht.1)]
      have h5 := mul_le_mul_of_nonneg_left h4 hR
      exact h2.trans (h3.trans (by convert h5 using 1 <;> ring))
    have hLower := (neg_le_abs _).trans hP
    have hSin := mul_le_mul_of_nonneg_left (sin_ge_nine_tenths ht0 htHi) hη
    have hQ := mul_le_mul_of_nonneg_right hBudget ht0
    linarith only [hLower,hSin,hQ]

noncomputable def middle (η R a b σ t : ℝ) : ℝ :=
  midExtra η R a b σ t + R*cos (t-b)*cos a

theorem middle_min_at_break {η R a b σ t : ℝ} (hη : 0 ≤ η) (hR : 0 ≤ R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hEnd : 2*b-a ≤ 3/4) (hσ : |σ| ≤ 1)
    (hBudget : R*b ≤ (9/10:ℝ)*η) (ht : t∈Icc a (2*b-a)) :
    middle η R a b σ a ≤ middle η R a b σ t := by
  have h1 := middle_extra_monotone hη hR ha hab hEnd hσ hBudget
    (show a∈Icc a (2*b-a) from ⟨le_rfl,by linarith⟩) ht ht.1
  have hAbs : |t-b| ≤ b-a := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hCos := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t-b)) (by linarith [Real.pi_gt_three] : b-a≤π) hAbs
  rw [show b-a=-(a-b) by ring,cos_neg,Real.cos_abs] at hCos
  have hC0 : 0 ≤ cos a := (cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩).le
  exact add_le_add h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCos hR) hC0)

/-- A quadratic lower bound for growth of the secant on the whole folded
range; written on the larger interval [0, π/2). -/
theorem secant_growth {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t < π/2) :
    (t^2-a^2)/2 ≤ 1/cos t-1/cos a := by
  let F : ℝ → ℝ := fun y => 1/cos y-y^2/2
  have hCos (y : ℝ) (hy : y∈Icc a t) : 0 < cos y :=
    cos_pos_of_mem_Ioo ⟨by linarith [hy.1,Real.pi_pos],hy.2.trans_lt ht⟩
  have hDeriv (y : ℝ) (hy : y∈Icc a t) :
      HasDerivAt F (sin y/(cos y)^2-y) y := by
    have H := ((hasDerivAt_const y (1:ℝ)).div (Real.hasDerivAt_cos y) (hCos y hy).ne').sub
      (((hasDerivAt_id y).pow 2).div_const 2)
    convert H using 1
    · rfl
    · simp
  have hF : MonotoneOn F (Icc a t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun y hy => (hDeriv y hy).continuousAt.continuousWithinAt
    · exact fun y hy => (hDeriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy'
      have hy : y∈Icc a t := interior_subset hy'
      rw [(hDeriv y hy).deriv]
      apply sub_nonneg.mpr
      have hy0 : 0 ≤ y := ha.trans hy.1
      have hY := le_tan hy0 (hy.2.trans_lt ht)
      have hc := hCos y hy
      have hs := sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [hy.2,Real.pi_pos])
      have hcc : (cos y)^2 ≤ cos y := by
        nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr (cos_le_one y))]
      rw [tan_eq_sin_div_cos] at hY
      exact hY.trans (div_le_div_of_nonneg_left hs (sq_pos_of_pos hc) hcc)
  have H := hF ⟨le_rfl,hat⟩ ⟨hat,le_rfl⟩ hat
  dsimp only [F] at H
  linarith only [H]

/-- The inscribed-disk estimate eventually exceeds the break candidate,
using only the certified scalar imbalance budget at the first break. -/
theorem terminal_bound_of_break {η R a b t candidate : ℝ}
    (hη : 0 ≤ η) (ha : 0 ≤ a) (hab : a ≤ b) (ht : 2*b-a ≤ t) (htπ : t < π/2)
    (hBudget : (1+tan a)*R*a ≤ 2*η*b)
    (hcand : candidate ≤ 1+η/cos a+(1+tan a)*R*a*(b-a)) :
    candidate ≤ 1+η/cos t := by
  have hat : a ≤ t := by linarith
  have ht₁ : 0 ≤ 2*b-a := by linarith
  have hSq := (sq_le_sq₀ ht₁ (ha.trans hat)).2 ht
  have hSec := secant_growth ha hat htπ
  have H : 2*b*(b-a) ≤ 1/cos t-1/cos a := by nlinarith only [hSq,hSec]
  have hH := mul_le_mul_of_nonneg_left H hη
  have hB := mul_le_mul_of_nonneg_right hBudget (sub_nonneg.mpr hab)
  have hEq : η*(1/cos t-1/cos a)=η/cos t-η/cos a := by ring
  rw [hEq] at hH
  nlinarith only [hcand,hH,hB]

#print axioms terminal_bound_of_break
#print axioms first_min_at_break
#print axioms first_min_at_zero
#print axioms middle_min_at_break
end P3Cyl8NOddScalar15t

