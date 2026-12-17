import p4_sharp_extra_gap_stage5z_1217_astra

namespace P4SharpExtra

theorem sharpGap_eq_gapB {d : ℕ} (hd : 3 ≤ d) : sharpGap d=gapB (gapK d) := by
  let k := gapK d
  have hd2 : 2 ≤ d := by omega
  have hklo := (gapK_bounds hd2).1
  have hk0 : 0 ≤ k := by dsimp [k]; linarith only [hklo]
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hKu : k ≤ 2/3 := by
    unfold k gapK
    exact (div_le_iff₀ (by linarith : 0<2*(d:ℝ))).2 (by linarith)
  have hks : k^2 ≤ (2/3:ℝ)^2 := pow_le_pow_left₀ hk0 hKu 2
  have hKu' : k ≤ 3/4 := by linarith
  have hB0 := gapB_nonneg hk0 hKu'
  have hB : gapB k ≤ 1/7 := by
    by_contra! ht
    have H1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/7) ht.le 2)
      (show 0 ≤ 1-k^2 by linarith)
    have H2 := mul_le_mul_of_nonneg_left ht.le (show 0 ≤ 4-2*k^2 by linarith)
    nlinarith only [gapB_polynomial hk0 hKu',H1,H2,hks]
  have HS : (2+gapB k)^2 ≤ (15/7:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith : 0 ≤ 2+gapB k) (by linarith) 2
  have hKpos : 0<1+k := by linarith
  have H8 : (15/7:ℝ)^2 ≤ 8/(1+k) := (le_div_iff₀ hKpos).2 (by linarith only [hKu])
  have hcap := Real.le_sqrt_of_sq_le (HS.trans H8)
  exact min_eq_left (by linarith only [hcap])

theorem sharpGap_dim_three : sharpGap 3=2/(7+3*Real.sqrt 6) := by
  have hk : gapK 3=2/3 := by norm_num [gapK]
  rw [sharpGap_eq_gapB (by norm_num : 3 ≤ 3),hk,gapB]
  have H : Real.sqrt (4-3*(2/3:ℝ)^2)=2*Real.sqrt 6/3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
    nlinarith only [h]
  rw [H]
  have hh0 : 0 ≤ Real.sqrt (6:ℝ) := Real.sqrt_nonneg _
  have hh1 : 0<7+3*Real.sqrt (6:ℝ) := by linarith
  have hh2 : 0<2*Real.sqrt (6:ℝ)/3+2-(2/3:ℝ)^2 := by linarith
  apply (div_eq_div_iff hh2.ne' hh1.ne').2
  ring

#print axioms sharpGap_eq_gapB
#print axioms sharpGap_dim_three

end P4SharpExtra
