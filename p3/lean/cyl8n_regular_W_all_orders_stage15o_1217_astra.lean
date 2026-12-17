import cyl8n_regular_angular_width_stage15o_1217_astra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! CYL8N 15o: identify the angular minimum with W for all orthogonal
poses and for proper poses, including both nontrivial residue cases. -/
namespace Cyl8Planar
open Set

theorem ray_mem_circle (θ : ℝ) : ray θ∈circle := by
  change dot (ray θ) (ray θ)=1
  rw [dot_ray,sub_self,Real.cos_zero]

theorem circle_parameter_exists {x : Plane} (hx : x∈circle) : ∃ θ, ray θ=x := by
  have H : (x 0)^2+(x 1)^2=1 := by
    change dot x x=1 at hx
    simpa only [dot,Fin.sum_univ_two,pow_two] using hx
  have h0 : |x 0| ≤ 1 := by
    by_contra! h
    have H1 := mul_pos (sub_pos.mpr h) (show 0 < |x 0|+1 by positivity)
    nlinarith only [H,H1,sq_abs (x 0),sq_nonneg (x 1)]
  let θ := Real.arccos (x 0)
  have hc : Real.cos θ=x 0 := Real.cos_arccos (abs_le.mp h0).1 (abs_le.mp h0).2
  have hs : Real.sin θ=|x 1| := by
    dsimp only [θ]; rw [Real.sin_arccos,show 1-(x 0)^2=(x 1)^2 by linarith only [H],
      Real.sqrt_sq_eq_abs]
  by_cases hz : 0 ≤ x 1
  · refine ⟨θ,?_⟩
    ext j
    fin_cases j <;> simp [ray,hc,hs,abs_of_nonneg hz]
  · refine ⟨-θ,?_⟩
    ext j
    fin_cases j <;> simp [ray,hc,hs,Real.cos_neg,Real.sin_neg,abs_of_neg (lt_of_not_ge hz)]

theorem regular_wall_compact {m : ℕ} (hm : 3 ≤ m) : IsCompact (regularWallPolygon m) := by
  have H : regularWallPolygon m = ⋂ j : Fin m, {x : Plane | dot (ray (normalAngle m j)) x ≤ 1} := by
    ext x; simp [regularWallPolygon,dot_ray_entries]
  have hc : IsClosed (regularWallPolygon m) := by
    rw [H]
    exact isClosed_iInter fun j=>isClosed_le (continuous_dot _) continuous_const
  apply (isCompact_closedBall (0:Plane) (radius m)).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (radius_pos hm).le).2
  intro j
  rw [Real.norm_eq_abs]
  have Hb (θ : ℝ) : dot (ray θ) x ≤ radius m := by
    have H := (regular_wall_directional_support hm θ).1 x hx
    exact H.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one _) (radius_pos hm).le)
  have h0 := Hb 0
  have h1 := Hb (Real.pi/2)
  have h2 := Hb Real.pi
  have h3 := Hb (-(Real.pi/2))
  simp [dot_ray_entries,Real.cos_neg,Real.sin_neg] at h0 h1 h2 h3
  fin_cases j
  · change |x 0| ≤ radius m
    exact abs_le.mpr ⟨by linarith only [h2],h0⟩
  · change |x 1| ≤ radius m
    exact abs_le.mpr ⟨by linarith only [h3],h1⟩

theorem ray_add_pi_eq_neg (θ : ℝ) : ray (θ+Real.pi)= -ray θ := by
  ext j
  fin_cases j <;> simp [ray,Pi.neg_apply,Real.cos_add_pi,Real.sin_add_pi]

def quarter (x : Plane) : Plane := fun i=> if i=0 then -x 1 else x 0

theorem ray_add_quarter (θ : ℝ) : ray (θ+Real.pi/2)=quarter (ray θ) := by
  ext j
  fin_cases j <;> simp [ray,quarter,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]

noncomputable def directionWidth (h : Plane→ℝ) (v : Plane) : ℝ := (h v+h (-v))/2

theorem directionWidth_neg (h : Plane→ℝ) (v : Plane) :
    directionWidth h (-v)=directionWidth h v := by simp [directionWidth,add_comm]

theorem angleWidth_eq_directionWidth (h : Plane→ℝ) (θ : ℝ) :
    angleWidth h θ=directionWidth h (ray θ) := by
  rw [angleWidth,ray_add_pi_eq_neg,directionWidth]

theorem pull_axis_neg (f : Frame) (i : Fin 2) :
    pull f (axis i (-1))= -pull f (axis i 1) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [pull,axis,Pi.neg_apply]

theorem halfWidth_pull_eq (h : Plane→ℝ) (f : Frame) (i : Fin 2) :
    halfWidth (fun u=>h (pull f u)) i=directionWidth h (pull f (axis i 1)) := by
  rw [halfWidth,directionWidth,pull_axis_neg]

theorem pull_first_unit (f : Frame) (hf : f∈frames) :
    pull f (axis 0 1)∈circle := by
  have H : (f.1 0)^2+(f.1 1)^2=1 := by
    have H : dot f.1 f.1=1 := hf.1
    simpa only [dot,Fin.sum_univ_two,pow_two] using H
  change dot (pull f (axis 0 1)) (pull f (axis 0 1))=1
  calc
    _=(f.1 0)^2+f.2^2*(f.1 1)^2 := by simp [dot,pull,axis,Fin.sum_univ_two]; ring
    _=1 := by rw [frame_sq f hf,one_mul,H]

theorem pull_second_first (f : Frame) (hf : f∈frames) :
    pull f (axis 1 1)=f.2 • quarter (pull f (axis 0 1)) := by
  ext j
  fin_cases j
  · have H := congrArg (fun t : ℝ=>t*f.1 1) (frame_sq f hf)
    simp [pull,axis,quarter,Pi.smul_apply,smul_eq_mul] at *
    nlinarith only [H]
  · simp [pull,axis,quarter,Pi.smul_apply,smul_eq_mul]

theorem oneScore_eq_anglePair_of_first {h : Plane→ℝ} {f : Frame} (hf : f∈frames)
    {θ : ℝ} (hθ : pull f (axis 0 1)=ray θ) :
    oneScore (fun u=>h (pull f u))=anglePairScore h θ := by
  unfold oneScore anglePairScore
  rw [halfWidth_pull_eq,halfWidth_pull_eq,hθ,pull_second_first f hf,hθ,
    angleWidth_eq_directionWidth,angleWidth_eq_directionWidth,ray_add_quarter]
  have H : f.2=1 ∨ f.2= -1 := by
    have hh : f.2∈({1,-1} : Set ℝ) := hf.2
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  rcases H with H|H
  · rw [H,one_smul]
  · rw [H,neg_one_smul,directionWidth_neg]

theorem oneScore_some_angle {h : Plane→ℝ} {f : Frame} (hf : f∈frames) :
    ∃ θ, oneScore (fun u=>h (pull f u))=anglePairScore h θ := by
  obtain ⟨θ,he⟩ := circle_parameter_exists (pull_first_unit f hf)
  exact ⟨θ,oneScore_eq_anglePair_of_first hf he.symm⟩

noncomputable def frameForAngle (θ : ℝ) : Frame := (ray (-θ),1)

theorem frameForAngle_proper (θ : ℝ) : frameForAngle θ∈properFrames :=
    ⟨ray_mem_circle _,by simp [frameForAngle]⟩

theorem frameForAngle_first (θ : ℝ) : pull (frameForAngle θ) (axis 0 1)=ray θ := by
  ext j
  fin_cases j <;> simp [pull,axis,frameForAngle,ray,Real.cos_neg,Real.sin_neg]

theorem least_single_fit_of_angle_minimum {P : Set Plane} {h : Plane→ℝ} (hs : IsSupport P h)
    {w : ℝ} (hm : IsLeast {x | ∃ θ, x=anglePairScore h θ} w) :
    IsLeast {x | SingleFits frames P x} w ∧ IsLeast {x | SingleFits properFrames P x} w := by
  have hfit : SingleFits properFrames P w := by
    obtain ⟨θ,hθ⟩ := hm.1
    let f := frameForAngle θ
    have hf : f∈properFrames := frameForAngle_proper θ
    refine ⟨f,hf,?_⟩
    exact (one_copy_translates_iff (imageBase_support hs f)).2
      (le_of_eq ((oneScore_eq_anglePair_of_first (properFrames_subset_frames hf) (frameForAngle_first θ)).trans hθ.symm))
  have hlow : ∀ k, SingleFits frames P k → w ≤ k := by
    rintro k ⟨f,hf,c,hc⟩
    obtain ⟨θ,hθ⟩ := oneScore_some_angle (h := h) hf
    have h₁ : w ≤ oneScore (fun u=>h (pull f u)) :=
      hm.2 (show oneScore (fun u=>h (pull f u))∈{x | ∃ θ, x=anglePairScore h θ} from ⟨θ,hθ⟩)
    exact h₁.trans (oneScore_le_of_fit (imageBase_support hs f) hc)
  exact ⟨⟨single_fit_all_iff_proper.mpr hfit,hlow⟩,
    ⟨hfit,fun _ hf=>hlow _ (single_fit_all_iff_proper.mpr hf)⟩⟩

/-- Exact normalized W when the number of sides is 2 modulo 4. -/
theorem regular_wall_W_even_two {m t : ℕ} (hm : 3 ≤ m) (hme : m=4*t+2) :
    IsLeast {k | SingleFits frames (regularWallPolygon m) k} (radius m*Real.cos (beta m/2)) ∧
    IsLeast {k | SingleFits properFrames (regularWallPolygon m) k} (radius m*Real.cos (beta m/2)) := by
  have hne : (regularWallPolygon m).Nonempty :=
    ⟨0,disc_one_subset_regular_wall m (interior_subset disc_one_interior_zero)⟩
  obtain ⟨h,hs⟩ := compact_support_exists (regular_wall_compact hm) hne
  exact least_single_fit_of_angle_minimum hs (anglePairScore_min_even_two hm hme hs)

/-- Exact normalized W for odd orders. -/
theorem regular_wall_W_odd {m t : ℕ} (hm : 3 ≤ m) (hmo : m=2*t+1) :
    IsLeast {k | SingleFits frames (regularWallPolygon m) k}
      (radius m*Real.cos (beta m/2)*Real.cos (beta m/4)) ∧
    IsLeast {k | SingleFits properFrames (regularWallPolygon m) k}
      (radius m*Real.cos (beta m/2)*Real.cos (beta m/4)) := by
  have hne : (regularWallPolygon m).Nonempty :=
    ⟨0,disc_one_subset_regular_wall m (interior_subset disc_one_interior_zero)⟩
  obtain ⟨h,hs⟩ := compact_support_exists (regular_wall_compact hm) hne
  exact least_single_fit_of_angle_minimum hs (anglePairScore_min_odd hm hmo hs)

#print axioms regular_wall_compact
#print axioms oneScore_some_angle
#print axioms least_single_fit_of_angle_minimum
#print axioms regular_wall_W_even_two
#print axioms regular_wall_W_odd


/-- Closed form for W for every normalized regular polygon with m ≥ 3. -/
noncomputable def regularWallW (m : ℕ) : ℝ :=
  if 4∣m then 1 else if m%2=0 then radius m*Real.cos (beta m/2)
    else radius m*Real.cos (beta m/2)*Real.cos (beta m/4)

/-- All three cases of the manuscript's formula for W in one
unconditional declaration, for the normalized wall model. -/
theorem regular_wall_W_all_orders {m : ℕ} (hm : 3 ≤ m) :
    IsLeast {k | SingleFits frames (regularWallPolygon m) k} (regularWallW m) ∧
    IsLeast {k | SingleFits properFrames (regularWallPolygon m) k} (regularWallW m) := by
  by_cases h4 : 4∣m
  · simpa only [regularWallW,ite_eq_left h4] using
      regular_wall_W_one_of_four_dvd (show 0 < m by omega) h4
  · by_cases h2 : m%2=0
    · have hn : m%4≠0 := by
        intro H
        exact h4 (Nat.dvd_of_mod_eq_zero H)
      have he : m=4*(m/4)+2 := by omega
      simpa only [regularWallW,ite_eq_right h4,ite_eq_left h2] using regular_wall_W_even_two hm he
    · have ho : m=2*(m/2)+1 := by omega
      simpa only [regularWallW,ite_eq_right h4,ite_eq_right h2] using regular_wall_W_odd hm ho

#print axioms regular_wall_W_all_orders

end Cyl8Planar
