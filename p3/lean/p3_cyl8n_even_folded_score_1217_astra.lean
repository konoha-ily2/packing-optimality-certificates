import p3_cyl8n_even_minimax_1217_astra
import p3_cyl8n_even_wall_arcs_1217_astra
import Mathlib.Analysis.Real.Pi.Bounds

/-! Minimum of the *actual* directional-support score after the
geometric problem has been folded to a facet-normal orientation. -/
namespace P3Cyl8NEvenFolded15t

open Real Set Cyl8Planar P3Cyl8NEven15t P3Cyl8NEvenArcs15t

noncomputable def eta : ℝ := 1/√2

noncomputable def wallScore (t x y : ℝ) : ℝ :=
  eta/cos t+(x+y)/2+tan t*((x-y)/2)

noncomputable def foldedScore (m : ℕ) (t : ℝ) : ℝ :=
  wallScore t (raySupport m (3*π/4+t)) (raySupport m (5*π/4+t))

private theorem eta_bounds : (7:ℝ)/10≤eta ∧ eta≤71/100 := by
  have hl : (100:ℝ)/71≤√2 := le_sqrt_of_sq_le (by norm_num)
  have hu : √(2:ℝ)≤10/7 := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by norm_num)).1
    rw [sq_sqrt (by norm_num)]
    norm_num
  have hp : 0<√(2:ℝ) := by positivity
  unfold eta
  constructor
  · apply (le_div_iff₀ hp).2
    linarith [hu]
  · apply (div_le_iff₀ hp).2
    linarith [hl]

private theorem sin_le_cos_of_le_quarter {x : ℝ} (h₀ : 0≤x) (h₁ : x≤π/4) :
    sin x≤cos x := by
  rw [←cos_pi_div_two_sub]
  exact cos_le_cos_of_nonneg_of_le_pi h₀ (by linarith [pi_pos]) (by linarith)

private theorem wallScore_first {R σ h t : ℝ} (hσ : σ=1 ∨ σ= -1) (hct : 0<cos t) :
    wallScore t (R*cos (t-σ*h)) (R*cos (t+σ*h))=firstScore eta R σ h t := by
  have hc : cos (σ*h)=cos h := by rcases hσ with rfl | rfl <;> simp
  have hs : sin (σ*h)=σ*sin h := by rcases hσ with rfl | rfl <;> simp
  unfold wallScore firstScore
  rw [cos_sub t (σ*h),cos_add t (σ*h),hc,hs,tan_eq_sin_div_cos]
  field_simp [hct.ne']
  nlinarith only [congrArg (fun x : ℝ => σ*R*sin h*x) (sin_sq_add_cos_sq t)]

private theorem wallScore_middle {R σ h t : ℝ} (hσ : σ=1 ∨ σ= -1) (hct : 0<cos t) :
    wallScore t (R*cos (t-2*h+σ*h)) (R*cos (t-2*h-σ*h))=
      middleCorrection eta R (-σ) h t+R*cos (t-2*h)*cos h := by
  have hc : cos (σ*h)=cos h := by rcases hσ with rfl | rfl <;> simp
  have hs : sin (σ*h)=σ*sin h := by rcases hσ with rfl | rfl <;> simp
  unfold wallScore middleCorrection
  rw [cos_add (t-2*h) (σ*h),cos_sub (t-2*h) (σ*h),hc,hs,tan_eq_sin_div_cos]
  field_simp [hct.ne']
  ring

private theorem wallScore_tail {t x y : ℝ} (h₀ : 0≤t) (h₁ : t≤π/4)
    (hx : 1≤x) (hy : 1≤y) : 1+eta/cos t≤wallScore t x y := by
  have hTan₀ := tan_nonneg_of_nonneg_of_le_pi_div_two h₀ (by linarith [pi_pos])
  have hct : 0<cos t := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos])
  have hTan₁ : tan t≤1 := by
    rw [tan_eq_sin_div_cos]
    exact (div_le_one hct).2 (sin_le_cos_of_le_quarter h₀ h₁)
  unfold wallScore
  nlinarith only [mul_le_mul_of_nonneg_left hx (show 0≤1+tan t by linarith),
    mul_le_mul_of_nonneg_left hy (show 0≤1-tan t by linarith)]

private theorem coeffs {m : ℕ} (hm : 10≤m) (hmod : m%8=2 ∨ m%8=6) :
    let h := halfStep m
    let σ := evenSign m
    let R := radius m
    0≤h ∧ 3*h≤π/4 ∧ (σ=1 ∨ σ= -1) ∧ 0≤R ∧ R*cos (2*h)=1 ∧
    sin h≤cos h ∧ 2*R*sin h≤eta ∧ 0≤R*(cos h-σ*sin h) ∧
    eta+σ*R*sin h≤R*(cos h-σ*sin h)*cos h^2 := by
  let h := halfStep m
  let σ := evenSign m
  let R := radius m
  change 0≤h ∧ 3*h≤π/4 ∧ (σ=1 ∨ σ= -1) ∧ 0≤R ∧ R*cos (2*h)=1 ∧
    sin h≤cos h ∧ 2*R*sin h≤eta ∧ 0≤R*(cos h-σ*sin h) ∧
    eta+σ*R*sin h≤R*(cos h-σ*sin h)*cos h^2
  have hm3 : 3≤m := by omega
  have hmR : (10:ℝ)≤m := by exact_mod_cast hm
  have hmpos : (0:ℝ)<m := by linarith
  have hβp := beta_pos (show 0<m by omega)
  have hβh : 2*h=beta m := by dsimp only [h,halfStep]; ring
  have hh₀ : 0≤h := by linarith
  have hβq : beta m≤π/10 := by
    unfold beta
    apply (div_le_iff₀ hmpos).2
    nlinarith only [Real.pi_pos,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hmR)]
  have hh₃ : 3*h≤π/4 := by linarith [pi_pos]
  have hhHi : h≤(4:ℝ)/25 := by linarith [pi_lt_d2]
  have hcLo : (49:ℝ)/50≤cos h := by
    nlinarith only [(sq_le_sq₀ hh₀ (by norm_num)).2 hhHi,one_sub_sq_div_two_le_cos (x := h)]
  have hcSq : ((49:ℝ)/50)^2≤cos h^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).2 hcLo
  have hc2Lo : (47:ℝ)/50≤cos (2*h) := by
    have hh2 : 2*h≤(8:ℝ)/25 := by linarith
    nlinarith only [(sq_le_sq₀ (show 0≤2*h by positivity) (by norm_num)).2 hh2,
      one_sub_sq_div_two_le_cos (x := 2*h)]
  have hR₀ : 0≤R := (radius_pos hm3).le
  have hRC : R*cos (2*h)=1 := by rw [hβh]; exact radius_cos hm3
  have hRLo : 1≤R := by
    have h := mul_le_mul_of_nonneg_left (cos_le_one (2*h)) hR₀
    rwa [hRC,mul_one] at h
  have hRHi : R≤(50:ℝ)/47 := by
    have h' := mul_le_mul_of_nonneg_left hc2Lo hR₀
    rw [hRC] at h'
    linarith
  have hs₀ : 0≤sin h := sin_nonneg_of_nonneg_of_le_pi hh₀ (by linarith [pi_pos])
  have hsHi : sin h≤(4:ℝ)/25 := (sin_le hh₀).trans hhHi
  have hsc : sin h≤cos h := by linarith
  have hη2 : 2*R*sin h≤eta := by
    have hb := mul_le_mul hRHi hsHi hs₀ (by norm_num : 0≤(50:ℝ)/47)
    linarith only [hb,eta_bounds.1]
  have hηR := mul_le_mul_of_nonneg_right hRLo (show 0≤eta by linarith [eta_bounds.1])
  have hB₀ : 0≤cos h-σ*sin h := by
    rcases hmod with hr | hr
    · simp only [σ,evenSign,hr,ite_true,neg_one_mul]
      linarith
    · simp only [σ,evenSign,hr,show ¬(6:ℕ)=2 by decide,ite_false,one_mul]
      exact sub_nonneg.mpr hsc
  have hA₀ : eta+σ*sin h≤(cos h-σ*sin h)*cos h^2 := by
    rcases hmod with hr | hr
    · simp only [σ,evenSign,hr,ite_true,neg_one_mul]
      have he : (49:ℝ)/50≤cos h-(-sin h) := by linarith
      have hh := mul_le_mul he hcSq (by norm_num) (by linarith : 0≤cos h-(-sin h))
      linarith only [hh,eta_bounds.2,hs₀]
    · have hm14 : 14≤m := by omega
      have hm14' : (14:ℝ)≤m := by exact_mod_cast hm14
      have hβ14 : beta m≤π/14 := by
        unfold beta
        apply (div_le_iff₀ hmpos).2
        nlinarith only [pi_pos,mul_nonneg pi_pos.le (sub_nonneg.mpr hm14')]
      have hsS : sin h≤(9:ℝ)/80 := (sin_le hh₀).trans (by linarith [pi_lt_d2])
      have he : (49:ℝ)/50-9/80≤cos h-sin h := by linarith
      have hh := mul_le_mul he hcSq (by norm_num) (sub_nonneg.mpr hsc)
      simp only [σ,evenSign,hr,show ¬(6:ℕ)=2 by decide,ite_false,one_mul]
      linarith only [hh,eta_bounds.2,hsS]
  have hσ : σ=1 ∨ σ= -1 := by dsimp only [σ,evenSign]; split_ifs <;> simp
  refine ⟨hh₀,hh₃,hσ,hR₀,hRC,hsc,hη2,mul_nonneg hR₀ hB₀,?_⟩
  nlinarith only [hηR,mul_le_mul_of_nonneg_left hA₀ hR₀]

/-- The score at t=π/(2m) is a genuine global minimum on the *folded*
    interval, for both even residue classes. This is not a statement
    equating the planar packing optimum with the folded score. -/
theorem even_folded_score_min {m : ℕ} (hm : 10≤m) (hmod : m%8=2 ∨ m%8=6)
    {t : ℝ} (ht₀ : 0≤t) (ht₁ : t≤π/4) :
    foldedScore m (halfStep m)≤foldedScore m t := by
  obtain ⟨hh,hh3,hσ,hR,hRC,hsc,hη2,hB,hA⟩ := coeffs hm hmod
  have hm3 : 3≤m := by omega
  refine folded_even_min (foldedScore m) hR hσ hh hh3 (by linarith [eta_bounds.1])
    hRC hsc hη2 hB hA ?_ ?_ ?_ t ht₀ ht₁
  · intro t ht hth
    obtain ⟨hx,hy⟩ := even_first_wall_supports hm3 hmod ht hth
    unfold foldedScore
    rw [hx,hy]
    exact wallScore_first hσ (cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos]))
  · intro t hht ht
    obtain ⟨hx,hy⟩ := even_middle_wall_supports hm3 hmod hht ht
    unfold foldedScore
    rw [hx,hy]
    exact wallScore_middle hσ (cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos]))
  · intro t ht hq
    exact wallScore_tail (by linarith) hq (ray_support_ge_one hm3 _) (ray_support_ge_one hm3 _)

theorem even_folded_score_value {m : ℕ} (hm : 10≤m) (hmod : m%8=2 ∨ m%8=6) :
    let h := halfStep m
    foldedScore m h=eta/cos h+radius m*(cos h^2+evenSign m*sin h^3/cos h) := by
  obtain ⟨hh,hh3,hσ,_,_,_,_,_,_⟩ := coeffs hm hmod
  have hm3 : 3≤m := by omega
  have hc : 0<cos (halfStep m) := cos_pos_of_mem_Ioo
    (by constructor <;> linarith [pi_pos])
  obtain ⟨hx,hy⟩ := even_first_wall_supports hm3 hmod hh (le_refl (halfStep m))
  dsimp only
  unfold foldedScore
  rw [hx,hy,wallScore_first hσ hc,first_score_break_value hc]

#print axioms even_folded_score_min
#print axioms even_folded_score_value

end P3Cyl8NEvenFolded15t
