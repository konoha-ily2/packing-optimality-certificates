import Mathlib.Tactic

/-! P4/LB1 5n: retain a small rational slack between the proved infeasibility
threshold (450) and the advertised strict bound for the infimum (500). -/
namespace P4QuantitativeBudget

theorem epsilon_margin_450 {d e c : ℝ} (hd : 2 ≤ d) (he : 0 ≤ e)
    (hemax : e ≤ 1 / (450 * d ^ 4)) (hc : 0 ≤ c)
    (hcmax : c ≤ 4 * d ^ 2 * e) :
    0 ≤ e + c ∧ e + c < 1 / (100 * d ^ 2) := by
  have hp : 0 < d := by linarith
  have htop : (1 + 4 * d ^ 2) * e ≤ (1 + 4 * d ^ 2) * (1 / (450 * d ^ 4)) :=
    mul_le_mul_of_nonneg_left hemax (by positivity)
  have hb : (1 + 4 * d ^ 2) / (450 * d ^ 4) < (9 / 2 * d ^ 2) / (450 * d ^ 4) := by
    apply div_lt_div_of_pos_right _ (by positivity)
    nlinarith
  have heq : (9 / 2 * d ^ 2) / (450 * d ^ 4) = 1 / (100 * d ^ 2) := by
    field_simp; ring
  rw [heq] at hb
  rw [mul_one_div] at htop
  exact ⟨add_nonneg he hc, (by nlinarith only [hcmax] : e + c ≤ (1+4*d^2)*e).trans_lt
    (htop.trans_lt hb)⟩

theorem physical_to_normalized_450 {d a : ℝ} (hd : 2 ≤ d)
    (hlo : 1 + 2/d ≤ a) (hhi : a ≤ 1 + 2/d + 1/(450*d^5)) :
    let S := d*(a-1)
    let e := S-2
    2 ≤ S ∧ 0 ≤ e ∧ e ≤ 1/(450*d^4) := by
  dsimp
  have hp : 0 < d := by linarith
  have hne := ne_of_gt hp
  have hl := mul_le_mul_of_nonneg_left hlo hp.le
  have hh := mul_le_mul_of_nonneg_left hhi hp.le
  have h1 : d * (1 + 2/d) = d+2 := by field_simp
  have h2 : d * (1 + 2/d + 1/(450*d^5)) = d+2+1/(450*d^4) := by field_simp
  rw [h1] at hl
  rw [h2] at hh
  exact ⟨by nlinarith only [hl], by nlinarith only [hl], by nlinarith only [hh]⟩

theorem gap_500_lt_gap_450 {d : ℝ} (hd : 0 < d) :
    1 + 2/d + 1/(500*d^5) < 1 + 2/d + 1/(450*d^5) := by
  apply add_lt_add_right
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [pow_pos hd 5]

/-- No compactness premise is needed for the advertised strict infimum bound
if infeasibility is verified on the slightly larger cutoff. -/
theorem inf_gt_gap_500 {d : ℝ} (hd : 0 < d) (A : Set ℝ) (hA : A.Nonempty)
    (h : ∀ a ∈ A, 1 + 2/d + 1/(450*d^5) < a) :
    1 + 2/d + 1/(500*d^5) < sInf A :=
  (gap_500_lt_gap_450 hd).trans_le (le_csInf hA (fun a ha => (h a ha).le))

#print axioms epsilon_margin_450
#print axioms physical_to_normalized_450
#print axioms gap_500_lt_gap_450
#print axioms inf_gt_gap_500

end P4QuantitativeBudget
