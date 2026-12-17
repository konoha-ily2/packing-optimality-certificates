import cyl8n_regular_directional_support_stage15o_1217_astra
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace P3Cyl8NRegularSmall15z
open Real Set Cyl8Planar

private theorem deriv_comparison {f : ℝ → ℝ} (hd : Differentiable ℝ f)
    (h0 : f 0 = 0) (hD : ∀ y, 0 < y → 0 ≤ deriv f y) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have M : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn hd.differentiableOn
    intro y hy
    exact hD y (by simpa only [interior_Ici, mem_Ioi] using hy)
  have q := M (by simp : (0:ℝ)∈Ici 0) hx hx
  simpa only [h0] using q

private theorem cos_le_c4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x^2/2 + x^4/24 := by
  let f (y : ℝ) := 1-y^2/2+y^4/24-cos y
  have h : 0 ≤ f x := by
    apply deriv_comparison (f := f) (by fun_prop) (by norm_num [f]) _ hx
    intro y hy
    have q := sin_ge_sub_cube hy.le
    simp (disch := fun_prop) [f]
    linarith only [q]
  dsimp only [f] at h
  linarith only [h]

private theorem sin_le_s5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x-x^3/6+x^5/120 := by
  let f (y : ℝ) := y-y^3/6+y^5/120-sin y
  have h : 0 ≤ f x := by
    apply deriv_comparison (f := f) (by fun_prop) (by norm_num [f]) _ hx
    intro y hy
    have q := cos_le_c4 hy.le
    simp (disch := fun_prop) [f]
    linarith only [q]
  dsimp only [f] at h
  linarith only [h]

private theorem c6_le_cos {x : ℝ} (hx : 0 ≤ x) : 1-x^2/2+x^4/24-x^6/720 ≤ cos x := by
  let f (y : ℝ) := cos y-(1-y^2/2+y^4/24-y^6/720)
  have h : 0 ≤ f x := by
    apply deriv_comparison (f := f) (by fun_prop) (by norm_num [f]) _ hx
    intro y hy
    have q := sin_le_s5 hy.le
    simp (disch := fun_prop) [f]
    linarith only [q]
  dsimp only [f] at h
  linarith only [h]

private theorem s7_le_sin {x : ℝ} (hx : 0 ≤ x) : x-x^3/6+x^5/120-x^7/5040 ≤ sin x := by
  let f (y : ℝ) := sin y-(y-y^3/6+y^5/120-y^7/5040)
  have h : 0 ≤ f x := by
    apply deriv_comparison (f := f) (by fun_prop) (by norm_num [f]) _ hx
    intro y hy
    have q := c6_le_cos hy.le
    simp (disch := fun_prop) [f]
    linarith only [q]
  dsimp only [f] at h
  linarith only [h]

noncomputable def piLo : ℝ := 3141592/1000000
noncomputable def piHi : ℝ := 3141593/1000000

private theorem scaled_pi {h : ℝ} (hh : 0 ≤ h) :
    h*piLo ≤ h*π ∧ h*π ≤ h*piHi :=
  ⟨mul_le_mul_of_nonneg_left (by have H := Real.pi_gt_d6.le; norm_num [piLo] at H ⊢; exact H) hh,
   mul_le_mul_of_nonneg_left (by have H := Real.pi_lt_d6.le; norm_num [piHi] at H ⊢; exact H) hh⟩

private theorem cos_lower {h w : ℝ} (hh : 0 ≤ h)
    (hw : w ≤ 1-(h*piHi)^2/2+(h*piLo)^4/24-(h*piHi)^6/720) :
    w ≤ cos (h*π) := by
  have ⟨hl,hu⟩ := scaled_pi hh
  have hn : 0 ≤ h*π := mul_nonneg hh pi_pos.le
  have l0 : 0 ≤ h*piLo := mul_nonneg hh (by norm_num [piLo])
  have a := pow_le_pow_left₀ hn hu 2
  have b := pow_le_pow_left₀ l0 hl 4
  have c := pow_le_pow_left₀ hn hu 6
  linarith only [c6_le_cos hn,a,b,c,hw]

private theorem cos_upper {h w : ℝ} (hh : 0 ≤ h)
    (hw : 1-(h*piLo)^2/2+(h*piHi)^4/24 ≤ w) :
    cos (h*π) ≤ w := by
  have ⟨hl,hu⟩ := scaled_pi hh
  have hn : 0 ≤ h*π := mul_nonneg hh pi_pos.le
  have l0 : 0 ≤ h*piLo := mul_nonneg hh (by norm_num [piLo])
  have a := pow_le_pow_left₀ l0 hl 2
  have b := pow_le_pow_left₀ hn hu 4
  linarith only [cos_le_c4 hn,a,b,hw]

private theorem sin_lower {h w : ℝ} (hh : 0 ≤ h)
    (hw : w ≤ h*piLo-(h*piHi)^3/6+(h*piLo)^5/120-(h*piHi)^7/5040) :
    w ≤ sin (h*π) := by
  have ⟨hl,hu⟩ := scaled_pi hh
  have hn : 0 ≤ h*π := mul_nonneg hh pi_pos.le
  have l0 : 0 ≤ h*piLo := mul_nonneg hh (by norm_num [piLo])
  have a := pow_le_pow_left₀ hn hu 3
  have b := pow_le_pow_left₀ l0 hl 5
  have c := pow_le_pow_left₀ hn hu 7
  linarith only [s7_le_sin hn,hl,a,b,c,hw]

private theorem from_bounds {B c s b x y C S L X Y : ℝ}
    (hc : C≤c) (hs : S≤s) (hb : L≤b)
    (hx : x≤X) (hy : y≤Y) (hC : 0<C) (hS : 0≤S) (hL : 0<L)
    (hX : 0≤X) (hY : 0≤Y) (px : 0≤B-X/L) (py : 0≤B-Y/L)
    (hm : 1 < C*(B-X/L)+S*(B-Y/L)) :
    (1+c*(x/b)+s*(y/b))/(c+s)<B := by
  have c0 : 0<c := hC.trans_le hc
  have s0 : 0≤s := hS.trans hs
  have hx' := div_le_div₀ hX hx hL hb
  have hy' := div_le_div₀ hY hy hL hb
  have a := mul_le_mul_of_nonneg_right (show B-X/L ≤ B-x/b by linarith only [hx']) c0.le
  have d := mul_le_mul_of_nonneg_right (show B-Y/L ≤ B-y/b by linarith only [hy']) s0
  have e := mul_le_mul_of_nonneg_right hc px
  have f := mul_le_mul_of_nonneg_right hs py
  apply (div_lt_iff₀ (add_pos_of_pos_of_nonneg c0 s0)).mpr
  linarith only [hm,a,d,e,f]

noncomputable def thetaFrac : ℕ → ℝ
| 10 => 8/40
| 11 => 11/44
| 12 => 8/48
| 13 => 12/52
| 14 => 12/56
| 15 => 12/60
| 16 => 16/64
| _ => 0

noncomputable def xFrac : ℕ → ℝ
| 10 => 4/40
| 11 => 3/44
| 12 => 4/48
| 13 => 4/52
| 14 => 0/56
| 15 => 4/60
| 16 => 4/64
| _ => 0

noncomputable def yFrac : ℕ → ℝ
| 10 => 0/40
| 11 => 3/44
| 12 => 4/48
| 13 => 2/52
| 14 => 4/56
| 15 => 2/60
| 16 => 4/64
| _ => 0

noncomputable def upper : ℕ → ℝ
| 10 => 1738/1000
| 11 => 1726/1000
| 12 => 1733/1000
| 13 => 1719/1000
| 14 => 1726/1000
| 15 => 1724/1000
| 16 => 1708/1000
| _ => 0

noncomputable def theta (m : ℕ) : ℝ := thetaFrac m*π
noncomputable def candidate (m : ℕ) : ℝ :=
  (1+cos (theta m)*(cos (xFrac m*π)/cos (beta m))+
    sin (theta m)*(cos (yFrac m*π)/cos (beta m)))/(cos (theta m)+sin (theta m))

theorem beta_eq_recip (m : ℕ) : beta m = (1/(m:ℝ))*π := by
  rw [beta,div_eq_mul_inv,one_div,mul_comm]

theorem theta_range {m : ℕ} (hm : 10≤m) (hM : m≤16) : 0 < theta m ∧ theta m < π/2 := by
  interval_cases m <;> constructor <;> norm_num [theta,thetaFrac] <;> nlinarith only [Real.pi_pos]

theorem upper_le_174 {m : ℕ} (hm : 10≤m) (hM : m≤16) : upper m ≤ 174/100 := by
  interval_cases m <;> norm_num [upper]

private theorem candidate_10 : candidate 10 < upper 10 := by
  unfold candidate theta
  rw [beta_eq_recip]
  simp only [thetaFrac,xFrac,yFrac,upper]
  apply from_bounds (C:=809016/1000000) (S:=587785/1000000) (L:=951056/1000000)
    (X:=951058/1000000) (Y:=1000000/1000000)
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact sin_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  all_goals norm_num

private theorem candidate_11 : candidate 11 < upper 11 := by
  unfold candidate theta
  rw [beta_eq_recip]
  simp only [thetaFrac,xFrac,yFrac,upper]
  apply from_bounds (C:=707103/1000000) (S:=707106/1000000) (L:=959492/1000000)
    (X:=977148/1000000) (Y:=977148/1000000)
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact sin_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  all_goals norm_num

private theorem candidate_12 : candidate 12 < upper 12 := by
  unfold candidate theta
  rw [beta_eq_recip]
  simp only [thetaFrac,xFrac,yFrac,upper]
  apply from_bounds (C:=866025/1000000) (S:=499999/1000000) (L:=965925/1000000)
    (X:=965927/1000000) (Y:=965927/1000000)
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact sin_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  all_goals norm_num

private theorem candidate_13 : candidate 13 < upper 13 := by
  unfold candidate theta
  rw [beta_eq_recip]
  simp only [thetaFrac,xFrac,yFrac,upper]
  apply from_bounds (C:=748508/1000000) (S:=663122/1000000) (L:=970941/1000000)
    (X:=970943/1000000) (Y:=992709/1000000)
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact sin_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  all_goals norm_num

private theorem candidate_14 : candidate 14 < upper 14 := by
  unfold candidate theta
  rw [beta_eq_recip]
  simp only [thetaFrac,xFrac,yFrac,upper]
  apply from_bounds (C:=781830/1000000) (S:=623489/1000000) (L:=974927/1000000)
    (X:=1000000/1000000) (Y:=974929/1000000)
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact sin_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  all_goals norm_num

private theorem candidate_15 : candidate 15 < upper 15 := by
  unfold candidate theta
  rw [beta_eq_recip]
  simp only [thetaFrac,xFrac,yFrac,upper]
  apply from_bounds (C:=809016/1000000) (S:=587785/1000000) (L:=978147/1000000)
    (X:=978148/1000000) (Y:=994522/1000000)
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact sin_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  all_goals norm_num

private theorem candidate_16 : candidate 16 < upper 16 := by
  unfold candidate theta
  rw [beta_eq_recip]
  simp only [thetaFrac,xFrac,yFrac,upper]
  apply from_bounds (C:=707103/1000000) (S:=707106/1000000) (L:=980785/1000000)
    (X:=980786/1000000) (Y:=980786/1000000)
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact sin_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_lower (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  · exact cos_upper (by norm_num) (by norm_num [piLo,piHi])
  all_goals norm_num

theorem candidate_lt_paper_bound {m : ℕ} (hm : 10≤m) (hM : m≤16) :
    candidate m < upper m := by
  interval_cases m <;> first
    | exact candidate_10
    | exact candidate_11
    | exact candidate_12
    | exact candidate_13
    | exact candidate_14
    | exact candidate_15
    | exact candidate_16

/-- Uniform radius bound needed for the applicability check. -/
theorem radius_le_109_of_ge_ten {m : ℕ} (hm : 10≤m) : radius m ≤ (109/100:ℝ) := by
  have h3 : 3≤m := by omega
  have b0 : 0<beta m := beta_pos (by omega)
  have hc : (10:ℝ)≤m := by exact_mod_cast hm
  have hp : (0:ℝ)<m := by linarith only [hc]
  have B : beta m≤(315/100:ℝ)/10 := by
    unfold beta
    exact (div_le_iff₀ hp).2 (by nlinarith only [Real.pi_lt_d2.le,hc])
  have U := pow_le_pow_left₀ b0.le B 2
  have L : (100/109:ℝ)≤cos (beta m) := by
    have H := Real.one_sub_sq_div_two_le_cos (x:=beta m)
    linarith only [U,H]
  unfold radius
  rw [←one_div]
  exact (div_le_iff₀ (cos_beta_pos h3)).2 (by linarith only [L])

#print axioms theta_range
#print axioms candidate_lt_paper_bound
#print axioms radius_le_109_of_ge_ten
end P3Cyl8NRegularSmall15z
