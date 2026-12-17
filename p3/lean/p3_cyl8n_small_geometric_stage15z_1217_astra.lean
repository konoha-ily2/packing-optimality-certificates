import p3_cyl8n_small_scalar_stage15z_1217_astra
import p3_cyl8n_regular_large_stage15z_1217_astra

/-! P3 15z-small: verified feasible candidates at the seven angles recorded
in §8.5. No minimum-angle or closed-form identification of K is asserted. -/
namespace P3Cyl8NRegularSmall15z

open Set Real Cyl8Planar
open P3Cyl8NRegularLarge15z (base encode_base wall_outer_radius)
open P3Cyl8NSupport15c P3Cyl8NPlanar15l

private theorem pull_normal (t : ℝ) : pull ((ray t,1):Frame) (ray t)=ray 0 := by
  ext i
  fin_cases i <;> simp [pull,ray] <;> nlinarith only [Real.sin_sq_add_cos_sq t]

private theorem pull_x (t : ℝ) : pull ((ray t,1):Frame) (axis 0 (-1))=ray (π-t) := by
  ext i
  fin_cases i <;> simp [pull,ray,axis,Real.cos_sub,Real.sin_sub]

private theorem pull_y (t : ℝ) : pull ((ray t,1):Frame) (axis 1 (-1))=ray (3*π/2-t) := by
  have h : 3*π/2-t = (π+π/2)-t := by ring
  rw [h]
  ext i
  fin_cases i <;> simp [pull,ray,axis,Real.cos_sub,Real.sin_sub,Real.cos_add,Real.sin_add]

private theorem support_arc_exact {m : ℕ} (hm : 3≤ m)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h)
    (a : ℝ) (k : ℤ)
    (hlo : 0≤a-2*beta m*(k:ℝ)) (hhi : a-2*beta m*(k:ℝ)≤2*beta m) :
    h (ray a) = radius m*cos (a-2*beta m*(k:ℝ)-beta m) := by
  have H := support_in_wall_arc hm k hlo hhi
  rw [show 2*beta m*(k:ℝ)+(a-2*beta m*(k:ℝ))=a by ring] at H
  obtain ⟨x,hx,ex⟩ := (hs (ray a)).2
  obtain ⟨y,hy,ey⟩ := H.2
  exact le_antisymm (ex ▸ H.1 x hx) (ey ▸ (hs (ray a)).1 y hy)

private theorem support_zero {m : ℕ} (hm : 3≤ m)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h) : h (ray 0)=1 := by
  have hp := (beta_pos (m:=m) (by omega)).le
  have T := support_arc_exact hm hs 0 0 (by simp) (by simp; linarith only [hp])
  simpa only [Int.cast_zero,mul_zero,sub_zero,zero_sub,Real.cos_neg,radius_cos hm] using T

private theorem wall_x_arc {m : ℕ} (hm : 10≤ m) (hM : m≤16) :
    ∃ k : ℤ, let d := π-theta m-2*beta m*(k:ℝ)
      0≤d ∧ d≤2*beta m ∧ cos (d-beta m)=cos (xFrac m*π) := by
  interval_cases m
  · refine ⟨4,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show π-theta 10-2*beta 10*((4:ℤ):ℝ)-beta 10 = -(xFrac 10*π) by
        norm_num [theta,thetaFrac,beta,xFrac] <;> ring]
      rw [Real.cos_neg]
  · refine ⟨4,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show π-theta 11-2*beta 11*((4:ℤ):ℝ)-beta 11 = -(xFrac 11*π) by
        norm_num [theta,thetaFrac,beta,xFrac] <;> ring]
      rw [Real.cos_neg]
  · refine ⟨5,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show π-theta 12-2*beta 12*((5:ℤ):ℝ)-beta 12 = -(xFrac 12*π) by
        norm_num [theta,thetaFrac,beta,xFrac] <;> ring]
      rw [Real.cos_neg]
  · refine ⟨5,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show π-theta 13-2*beta 13*((5:ℤ):ℝ)-beta 13 = -(xFrac 13*π) by
        norm_num [theta,thetaFrac,beta,xFrac] <;> ring]
      rw [Real.cos_neg]
  · refine ⟨5,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show π-theta 14-2*beta 14*((5:ℤ):ℝ)-beta 14 = -(xFrac 14*π) by
        norm_num [theta,thetaFrac,beta,xFrac] <;> ring]
      rw [Real.cos_neg]
  · refine ⟨6,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show π-theta 15-2*beta 15*((6:ℤ):ℝ)-beta 15 = -(xFrac 15*π) by
        norm_num [theta,thetaFrac,beta,xFrac] <;> ring]
      rw [Real.cos_neg]
  · refine ⟨6,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show π-theta 16-2*beta 16*((6:ℤ):ℝ)-beta 16 = -(xFrac 16*π) by
        norm_num [theta,thetaFrac,beta,xFrac] <;> ring]
      rw [Real.cos_neg]

private theorem wall_y_arc {m : ℕ} (hm : 10≤ m) (hM : m≤16) :
    ∃ k : ℤ, let d := 3*π/2-theta m-2*beta m*(k:ℝ)
      0≤d ∧ d≤2*beta m ∧ cos (d-beta m)=cos (yFrac m*π) := by
  interval_cases m
  · refine ⟨6,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show 3*π/2-theta 10-2*beta 10*((6:ℤ):ℝ)-beta 10 = yFrac 10*π by
        norm_num [theta,thetaFrac,beta,yFrac] <;> ring]
  · refine ⟨6,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show 3*π/2-theta 11-2*beta 11*((6:ℤ):ℝ)-beta 11 = yFrac 11*π by
        norm_num [theta,thetaFrac,beta,yFrac] <;> ring]
  · refine ⟨8,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show 3*π/2-theta 12-2*beta 12*((8:ℤ):ℝ)-beta 12 = -(yFrac 12*π) by
        norm_num [theta,thetaFrac,beta,yFrac] <;> ring]
      rw [Real.cos_neg]
  · refine ⟨8,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show 3*π/2-theta 13-2*beta 13*((8:ℤ):ℝ)-beta 13 = -(yFrac 13*π) by
        norm_num [theta,thetaFrac,beta,yFrac] <;> ring]
      rw [Real.cos_neg]
  · refine ⟨9,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show 3*π/2-theta 14-2*beta 14*((9:ℤ):ℝ)-beta 14 = -(yFrac 14*π) by
        norm_num [theta,thetaFrac,beta,yFrac] <;> ring]
      rw [Real.cos_neg]
  · refine ⟨9,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show 3*π/2-theta 15-2*beta 15*((9:ℤ):ℝ)-beta 15 = yFrac 15*π by
        norm_num [theta,thetaFrac,beta,yFrac] <;> ring]
  · refine ⟨10,?_,?_,?_⟩
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · norm_num [theta,thetaFrac,beta] <;> linarith only [Real.pi_pos]
    · rw [show 3*π/2-theta 16-2*beta 16*((10:ℤ):ℝ)-beta 16 = -(yFrac 16*π) by
        norm_num [theta,thetaFrac,beta,yFrac] <;> ring]
      rw [Real.cos_neg]


theorem score_at_table_angle {m : ℕ} (hm : 10≤ m) (hM : m≤16)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h) :
    score (fun z => h (pull ((ray (theta m),1):Frame) z)) (ray (theta m)) =
      candidate m := by
  let t := theta m
  let f : Frame := (ray t,1)
  change score (fun z => h (pull f z)) (ray t) = candidate m
  have H := theta_range hm hM
  have h3 : 3≤ m := by omega
  have c : 0 < cos t := cos_pos_of_mem_Ioo ⟨by dsimp [t]; linarith only [H.1,pi_pos],H.2⟩
  have s : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi H.1.le
    (H.2.le.trans (by linarith only [pi_pos]))
  obtain ⟨kx,hx,hx',dx⟩ := wall_x_arc hm hM
  obtain ⟨ky,hy,hy',dy⟩ := wall_y_arc hm hM
  have hxS := support_arc_exact h3 hs (π-t) kx hx hx'
  have hyS := support_arc_exact h3 hs (3*π/2-t) ky hy hy'
  rw [dx] at hxS
  rw [dy] at hyS
  have hp0 : h (pull f (ray t)) = 1 := by
    rw [show f=(ray t,1) from rfl,pull_normal,support_zero h3 hs]
  have hpx : h (pull f (axis 0 (-1))) = cos (xFrac m*π)/cos (beta m) := by
    rw [show f=(ray t,1) from rfl,pull_x,hxS,radius,div_eq_mul_inv,mul_comm]
  have hpy : h (pull f (axis 1 (-1))) = cos (yFrac m*π)/cos (beta m) := by
    rw [show f=(ray t,1) from rfl,pull_y,hyS,radius,div_eq_mul_inv,mul_comm]
  unfold candidate
  rw [score]
  change (h (pull f (ray t))+weighted (ray t) (fun z => h (pull f z)))/mass (ray t) = _
  rw [hp0]
  simp [weighted,mass,Fin.sum_univ_two,ray,abs_of_pos c,abs_of_nonneg s,polarity,
    not_lt.mpr c.le,not_lt.mpr s,hpx,hpy,t] <;> ring

/-- Two genuinely fitted planar copies at the nominated bound, using proper
rotations. A comparison with the true planar minimum follows immediately. -/
theorem nominated_fit {m : ℕ} (hm : 10≤ m) (hM : m≤16) :
    FitsFamily (fun f : properFrames => imageBase (regularWallPolygon m) f.val) (candidate m) := by
  have h3 : 3≤ m := by omega
  have hin := disc_one_subset_regular_wall m
  have hout : regularWallPolygon m⊆disc (109/100) := by
    intro q hq
    have H : dot q q≤(radius m)^2 := wall_outer_radius h3 hq
    change dot q q≤(109/100:ℝ)^2
    exact H.trans ((sq_le_sq₀ (radius_pos h3).le (by norm_num)).2 (radius_le_109_of_ge_ten hm))
  obtain ⟨h,hs⟩ := compact_support_exists (regular_wall_compact h3)
    ⟨0, hin (interior_subset disc_one_interior_zero)⟩
  let t := theta m
  let f : Frame := (ray t,1)
  have hf : f∈frames := ⟨ray_mem_circle t,by simp [f]⟩
  have hv := circle_nonzero (ray_mem_circle t)
  have H := proper_fit_at_frame_score hs hin hout hf hv
  change FitsFamily (fun g : properFrames => imageBase (regularWallPolygon m) g.val)
    (score (fun z => h (pull f z)) (ray t)) at H
  rw [show f=(ray (theta m),1) from rfl,show t=theta m from rfl,score_at_table_angle hm hM hs] at H
  exact H

theorem actual_K_lt_table {m : ℕ} (hm : 10≤ m) (hM : m≤16) {K : ℝ}
    (hK : P3Cyl8NLower15r.PlanarLeast (base m) K) : K < upper m := by
  unfold P3Cyl8NLower15r.PlanarLeast at hK
  rw [encode_base] at hK
  exact (hK.2 (fit_proper_to_all (nominated_fit hm hM))).trans_lt (candidate_lt_paper_bound hm hM)

theorem actual_K_lt_174 {m : ℕ} (hm : 10≤ m) (hM : m≤16) {K : ℝ}
    (hK : P3Cyl8NLower15r.PlanarLeast (base m) K) : K < 174/100 :=
  (actual_K_lt_table hm hM hK).trans_le (upper_le_174 hm hM)

/-- Existence of the genuine planar lower threshold and the side/cap premises
for all seven small orders. -/
theorem exists_small_regular_K {m : ℕ} (hm : 10≤ m) (hM : m≤16) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧
      (17/10:ℝ)≤K ∧ K<174/100 := by
  let P := regularWallPolygon m
  have h3 : 3≤ m := by omega
  have hp : Convex ℝ P := by
    rw [show P=regularWallPolygon m from rfl,←cornerHull_eq_regularWallPolygon h3]
    exact convex_convexHull ℝ _
  have hin : disc 1⊆P := disc_one_subset_regular_wall m
  have hout : P⊆disc (109/100) := by
    intro q hq
    have H : dot q q≤(radius m)^2 := wall_outer_radius h3 hq
    change dot q q≤(109/100:ℝ)^2
    exact H.trans ((sq_le_sq₀ (radius_pos h3).le (by norm_num)).2 (radius_le_109_of_ge_ten hm))
  obtain ⟨h,hs,f,hf,v,hv,_,hK⟩ := orthogonal_image_score_attained (regular_wall_compact h3) hp hin hout
  have hlo := kappa_le_score (imageBase_support hs f)
    (imageBase_inner_disc hin hf) (circle_nonzero hv)
  have hK' : P3Cyl8NLower15r.PlanarLeast (base m) (score (fun z => h (pull f z)) v) := by
    unfold P3Cyl8NLower15r.PlanarLeast
    rw [encode_base]
    exact hK
  exact ⟨_,hK',P3Cyl8NNonagonSpec15v.kappa_lower_170.trans hlo,actual_K_lt_174 hm hM hK'⟩

#print axioms score_at_table_angle
#print axioms nominated_fit
#print axioms actual_K_lt_table
#print axioms actual_K_lt_174
#print axioms exists_small_regular_K
end P3Cyl8NRegularSmall15z
