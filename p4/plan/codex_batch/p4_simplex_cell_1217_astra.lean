import Mathlib

/-! P4 simplex-cell scalar layer. These theorems assume the combinatorial
cardinal bounds and do not yet formalize the geometric generator formula. -/
namespace P4SimplexCell

noncomputable def distSq (d a b c : ℕ) : ℝ :=
  ((d : ℝ) + 1) * ((a : ℝ) + (b : ℝ) - 2 * (c : ℝ)) /
    ((d : ℝ) * (a : ℝ) * (b : ℝ))

def Exceptional (d a b : ℕ) : Prop :=
  (a = 1 ∧ b = d + 1) ∨ (b = 1 ∧ a = d + 1)

theorem distSq_swap (d a b c : ℕ) : distSq d a b c = distSq d b a c := by
  unfold distSq
  ring

theorem distSq_single_gap {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (hbd : b ≤ d) :
    distSq d 1 b 1 ≤ 1 - 1 / (d : ℝ)^2 := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbdR : (b : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbd
  have hp : (0 : ℝ) < (d : ℝ) := by linarith
  have hbp : (0 : ℝ) < (b : ℝ) := by linarith
  have honed : ((b : ℝ)-1) / (b : ℝ) ≤ ((d : ℝ)-1) / (d : ℝ) := by
    apply (div_le_div_iff₀ hbp hp).mpr
    nlinarith only [hbdR]
  calc
    distSq d 1 b 1 = ((d : ℝ)+1)/(d : ℝ) * (((b : ℝ)-1)/(b : ℝ)) := by
      unfold distSq
      push_cast
      field_simp
      ring
    _ ≤ ((d : ℝ)+1)/(d : ℝ) * (((d : ℝ)-1)/(d : ℝ)) :=
      mul_le_mul_of_nonneg_left honed (by positivity)
    _ = 1 - 1/(d : ℝ)^2 := by
      field_simp
      ring

theorem distSq_two_gap {d a b c : ℕ} (hd : 2 ≤ d) (ha : 2 ≤ a)
    (hb : 2 ≤ b) (hc : 1 ≤ c) :
    distSq d a b c ≤ 1 - 1 / (d : ℝ)^2 := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hp : (0 : ℝ) < (d : ℝ) := by linarith
  have hap : (0 : ℝ) < (a : ℝ) := by linarith
  have hbp : (0 : ℝ) < (b : ℝ) := by linarith
  have hab : (a : ℝ) + (b : ℝ) - 2*(c : ℝ) ≤ (a : ℝ)*(b : ℝ)/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr haR) (sub_nonneg.mpr hbR), hcR]
  have hf : (d : ℝ) + 1 ≥ 0 := by linarith
  calc
    distSq d a b c ≤ ((d : ℝ)+1)*((a : ℝ)*(b : ℝ)/2) /
        ((d : ℝ)*(a : ℝ)*(b : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hf) (by positivity)
    _ = ((d : ℝ)+1)/(2*(d : ℝ)) := by field_simp
    _ ≤ 1 - 1/(d : ℝ)^2 := by
      have h : 1 - 1/(d : ℝ)^2 - ((d : ℝ)+1)/(2*(d : ℝ)) =
          ((d : ℝ)+1)*((d : ℝ)-2)/(2*(d : ℝ)^2) := by
        field_simp
        ring
      exact sub_nonneg.mp (h.trans_ge (by positivity))

theorem distSq_exception {d a b c : ℕ} (hd : 2 ≤ d) (hca : c ≤ a) (hcb : c ≤ b)
    (hc : 1 ≤ c) (hex : Exceptional d a b) : distSq d a b c = 1 := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : (0 : ℝ) < (d : ℝ) := by linarith
  have hdp : (0 : ℝ) < (d : ℝ)+1 := by positivity
  rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : c = 1 := by omega
    subst c
    unfold distSq
    push_cast
    field_simp
    ring
  · rw [distSq_swap]
    have : c = 1 := by omega
    subst c
    unfold distSq
    push_cast
    field_simp
    ring

theorem distSq_nonexception {d a b c : ℕ} (hd : 2 ≤ d) (hc : 1 ≤ c)
    (hca : c ≤ a) (hcb : c ≤ b) (ha : a ≤ d+1) (hb : b ≤ d+1)
    (h : ¬ Exceptional d a b) : distSq d a b c ≤ 1 - 1 / (d : ℝ)^2 := by
  by_cases h1 : a = 1
  · have hbd : b ≤ d := by
      by_contra hn
      exact h (Or.inl ⟨h1, by omega⟩)
    have hcone : c = 1 := by omega
    subst a
    subst c
    exact distSq_single_gap hd (by omega) hbd
  by_cases h2 : b = 1
  · have had : a ≤ d := by
      by_contra hn
      exact h (Or.inr ⟨h2, by omega⟩)
    have hcone : c = 1 := by omega
    subst b
    subst c
    rw [distSq_swap]
    exact distSq_single_gap hd (by omega) had
  exact distSq_two_gap hd (by omega) (by omega) hc

theorem distSq_one_iff {d a b c : ℕ} (hd : 2 ≤ d) (hc : 1 ≤ c)
    (hca : c ≤ a) (hcb : c ≤ b) (ha : a ≤ d+1) (hb : b ≤ d+1) :
    distSq d a b c = 1 ↔ Exceptional d a b := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : (0 : ℝ) < (d : ℝ) := by linarith
  constructor
  · intro he
    by_contra hn
    have hh := distSq_nonexception hd hc hca hcb ha hb hn
    have hgap : 0 < 1 / (d : ℝ)^2 := by positivity
    linarith
  · exact distSq_exception hd hca hcb hc

theorem distSq_diameter {d a b c : ℕ} (hd : 2 ≤ d) (hc : 1 ≤ c)
    (hca : c ≤ a) (hcb : c ≤ b) (ha : a ≤ d+1) (hb : b ≤ d+1) :
    distSq d a b c ≤ 1 := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : (0 : ℝ) < (d : ℝ) := by linarith
  by_cases hh : Exceptional d a b
  · exact (distSq_exception hd hca hcb hc hh).le
  · have hgap : 0 ≤ 1 / (d : ℝ)^2 := by positivity
    have h := distSq_nonexception hd hc hca hcb ha hb hh
    linarith

theorem dist_nonspecial {d D : ℝ} (hd : 2 ≤ d) (_hD : 0 ≤ D)
    (hh : D^2 ≤ 1 - 1/d^2) : D ≤ 1 - 1/(2*d^2) := by
  have hp : 0 < d := by linarith
  have hi : 0 < 1/(2*d^2) := by positivity
  have hzero : 0 ≤ 1-1/(2*d^2) := by
    have h : 1/(2*d^2) ≤ 1 := (div_le_iff₀ (by positivity : 0<2*d^2)).mpr (by nlinarith)
    linarith
  have hrel : 1 - 1/d^2 ≤ (1-1/(2*d^2))^2 := by
    have h : 1/d^2 = 2*(1/(2*d^2)) := by field_simp
    rw [h]
    nlinarith [sq_nonneg (1/(2*d^2))]
  nlinarith [hrel, mul_nonneg _hD hzero]

theorem epsilon_margin {d e c : ℝ} (hd : 2 ≤ d) (hc : 0 ≤ c)
    (he : e = 1/(500*d^4)) (hcmax : c ≤ 4*d^2*e) :
    0 ≤ e+c ∧ e+c < 1/(100*d^2) := by
  have hp : 0 < d := by linarith
  have hepos : 0 < e := he ▸ (by positivity)
  constructor
  · linarith
  have hsmall : (1+4*d^2)*e < 1/(100*d^2) := by
    rw [he]
    have hh : (1+4*d^2)/(500*d^4) < (5*d^2)/(500*d^4) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      nlinarith
    have hid : (5*d^2)/(500*d^4) = 1/(100*d^2) := by field_simp; norm_num
    simpa only [mul_one_div, hid] using hh
  nlinarith only [hsmall, hcmax]

theorem rounding_margin {d E : ℝ} (hd : 2 ≤ d) (hE : 0 ≤ E)
    (hmax : E < 1/(100*d^2)) : 2*(3*Real.sqrt E+5*E) < 1/d := by
  have hp : 0 < d := by linarith
  have hpos : 0 < 1/(10*d) := by positivity
  have hh : (1/(10*d))^2 = 1/(100*d^2) := by field_simp; norm_num
  have hroot : Real.sqrt E < 1/(10*d) := by
    have hsq := Real.sq_sqrt hE
    have hnon := Real.sqrt_nonneg E
    rw [← hh] at hmax
    nlinarith
  have hEs : E < 1/(100*d) := by
    apply hmax.trans_le
    apply (div_le_div_iff₀ (by positivity : 0<100*d^2) (by positivity : 0<100*d)).mpr
    nlinarith
  have h1 : (1/d) = 10*(1/(10*d)) := by field_simp
  have h2 : (1/(10*d)) = 10*(1/(100*d)) := by field_simp; norm_num
  linarith

theorem rounding_margin_from_epsilon {d e c : ℝ} (hd : 2 ≤ d) (hc : 0 ≤ c)
    (he : e = 1/(500*d^4)) (hcmax : c ≤ 4*d^2*e) :
    2*(3*Real.sqrt (e+c)+5*(e+c)) < 1/d := by
  obtain ⟨hn,hm⟩ := epsilon_margin hd hc he hcmax
  exact rounding_margin hd hn hm

theorem exceptional_mass {x0 xv y0 yv q : ℝ}
    (hx0 : 0 ≤ x0) (_hxv : 0 ≤ xv) (hy0 : 0 ≤ y0) (hyv : 0 ≤ yv)
    (hx : x0+xv ≤ 1) (hy : y0+yv ≤ 1)
    (hm : 1-q ≤ x0*yv+xv*y0) :
    1-q ≤ x0 ∨ (1-q ≤ xv ∧ 1-2*q ≤ y0) := by
  have hmax : x0*yv+xv*y0 ≤ max x0 xv := by
    have h0 := mul_le_mul_of_nonneg_right (le_max_left x0 xv) hyv
    have hv := mul_le_mul_of_nonneg_right (le_max_right x0 xv) hy0
    have hh := mul_le_mul_of_nonneg_left hy (hx0.trans (le_max_left x0 xv))
    nlinarith only [h0, hv, hh]
  rcases le_total xv x0 with h | h
  · exact Or.inl (hm.trans (by simpa only [max_eq_left h] using hmax))
  · have hlarge : 1-q ≤ xv := hm.trans (by simpa only [max_eq_right h] using hmax)
    have hu : x0*yv+xv*y0 ≤ x0+y0 := by
      have h0 := mul_le_mul_of_nonneg_left (show yv ≤ 1 by linarith) hx0
      have hv := mul_le_mul_of_nonneg_right (show xv ≤ 1 by linarith) hy0
      linarith only [h0, hv]
    exact Or.inr ⟨hlarge, by linarith only [hm, hx, hlarge, hu]⟩

#print axioms distSq_one_iff
#print axioms distSq_nonexception
#print axioms distSq_diameter
#print axioms dist_nonspecial
#print axioms epsilon_margin
#print axioms rounding_margin_from_epsilon
#print axioms exceptional_mass


theorem weighted_exception_bound {α : Type*} (s : Finset α) (w r : α → ℝ)
    (special : α → Prop) [DecidablePred special] {D : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (htotal : ∑ i ∈ s, w i = 1)
    (hr : ∀ i ∈ s, r i ≤ if special i then 1 else D) :
    (∑ i ∈ s, w i*r i) ≤
      1-(1-D)*(1-∑ i ∈ s, if special i then w i else 0) := by
  calc
    _ ≤ ∑ i ∈ s, w i*(if special i then 1 else D) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hr i hi) (hw i hi)
    _ = ∑ i ∈ s, (w i*D+(if special i then w i else 0)*(1-D)) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hn : special i <;> simp only [hn, ite_true, ite_false] <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, htotal, ← Finset.sum_mul]
      ring

theorem exceptional_mass_required {d e m v : ℝ} (hd : 2 ≤ d) (he : 0 ≤ e)
    (hlo : 2/(2+e) ≤ v) (hhi : v ≤ 1-(1/(2*d^2))*(1-m)) :
    1 - 2*d^2*e/(2+e) ≤ m := by
  have hdp : 0 < d := by linarith
  have hep : 0 < 2+e := by linarith
  have hden : 0 < 2*d^2 := by positivity
  have hh : (1-m)/(2*d^2) ≤ e/(2+e) := by
    have h1 : 1-2/(2+e) = e/(2+e) := by
      field_simp
      ring
    have h2 : (1-m)/(2*d^2) = (1/(2*d^2))*(1-m) := by ring
    linarith only [h1, h2, hlo, hhi]
  have hh' := (div_le_iff₀ hden).mp hh
  have h3 : (e/(2+e))*(2*d^2) = 2*d^2*e/(2+e) := by ring
  linarith only [hh',h3]

theorem central_weight_to_epsilon {d e q c : ℝ} (he : 0 ≤ e)
    (hq : q = 2*d^2*e/(2+e)) (hc : c ≤ 2*q*(2+e)) :
    c ≤ 4*d^2*e := by
  have hep : 0 < 2+e := by linarith
  have h : 2*q*(2+e) = 4*d^2*e := by
    rw [hq]
    field_simp
    ring
  linarith only [hc,h]

theorem discrete_inner_product {d j : ℕ} (hd : 2 ≤ d)
    (h : |((d : ℝ)-2*(j : ℝ))/(d : ℝ) - (-1/(d : ℝ))| < 1/(d : ℝ)) :
    ((d : ℝ)-2*(j : ℝ))/(d : ℝ) = -1/(d : ℝ) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : (0 : ℝ) < (d : ℝ) := by linarith
  have hh : ((d : ℝ)-2*(j : ℝ))/(d : ℝ) - (-1/(d : ℝ)) =
      ((d : ℝ)-2*(j : ℝ)+1)/(d : ℝ) := by ring
  rw [hh, abs_div, abs_of_pos hp] at h
  have hm := (div_lt_div_iff_of_pos_right hp).mp h
  have hi := abs_lt.mp hm
  have h1 : (-1 : ℤ) < (d : ℤ)-2*(j : ℤ)+1 := by exact_mod_cast hi.1
  have h2 : (d : ℤ)-2*(j : ℤ)+1 < 1 := by exact_mod_cast hi.2
  have hzero : (d : ℤ)-2*(j : ℤ)+1 = 0 := by omega
  have hz : (d : ℝ)-2*(j : ℝ)+1 = 0 := by exact_mod_cast hzero
  have hx : (d : ℝ)-2*(j : ℝ) = -1 := by linarith only [hz]
  rw [hx]

#print axioms weighted_exception_bound
#print axioms exceptional_mass_required
#print axioms central_weight_to_epsilon
#print axioms discrete_inner_product

end P4SimplexCell
