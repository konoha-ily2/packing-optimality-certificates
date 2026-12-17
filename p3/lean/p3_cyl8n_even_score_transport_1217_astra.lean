import p3_cyl8n_even_folded_score_1217_astra

/-! Identification of the folded scalar score with a genuine planar
    support score in the representative proper-rotation frame. -/
namespace P3Cyl8NEvenTransport15t

open Real Set Cyl8Planar P3Cyl8NEvenArcs15t P3Cyl8NEvenFolded15t

noncomputable def rotationFrame (θ : ℝ) : Frame := (ray θ,1)

theorem rotationFrame_proper (θ : ℝ) : rotationFrame θ∈properFrames := by
  have hc : ray θ∈circle := by change dot (ray θ) (ray θ)=1; rw [dot_ray,sub_self,cos_zero]
  exact ⟨hc,by simp [rotationFrame]⟩

private theorem pull_ray_self (θ : ℝ) : pull (rotationFrame θ) (ray θ)=ray 0 := by
  ext i
  fin_cases i
  · simp [pull,rotationFrame,ray]
    nlinarith only [sin_sq_add_cos_sq θ]
  · simp [pull,rotationFrame,ray]
    ring

private theorem pull_wall_x (θ : ℝ) : pull (rotationFrame θ) (axis 0 (-1))=ray (π-θ) := by
  ext i
  fin_cases i <;> simp [pull,rotationFrame,axis,ray,cos_pi_sub,sin_pi_sub]

private theorem pull_wall_y (θ : ℝ) : pull (rotationFrame θ) (axis 1 (-1))=ray (3*π/2-θ) := by
  rw [show 3*π/2-θ=π+(π/2-θ) by ring]
  ext i
  fin_cases i <;> simp [pull,rotationFrame,axis,ray,cos_add,sin_add,
    cos_pi_div_two_sub,sin_pi_div_two_sub]

private theorem support_value {m : ℕ} (hm : 3≤m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (θ : ℝ) : h (ray θ)=raySupport m θ := by
  obtain ⟨ha,x,hx,hxE⟩ := regular_wall_directional_support hm θ
  obtain ⟨y,hy,hyE⟩ := (hs (ray θ)).2
  unfold raySupport
  exact le_antisymm (hyE ▸ ha y hy) (hxE ▸ (hs _).1 x hx)

private theorem support_normal {m : ℕ} (hm : 3≤m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) : h (ray 0)=1 := by
  obtain ⟨ha,x,hx,hxE⟩ := support_in_wall_arc hm 0 (s := 0) le_rfl
    (mul_nonneg (by norm_num) (beta_pos (show 0<m by omega)).le)
  simp only [Int.cast_zero,mul_zero,zero_add,zero_sub,cos_neg,radius_cos hm] at ha hxE
  obtain ⟨y,hy,hyE⟩ := (hs (ray 0)).2
  exact le_antisymm (hyE ▸ ha y hy) (hxE ▸ (hs _).1 x hx)

private theorem eta_eq : eta=√(2:ℝ)/2 := by
  unfold eta
  have hp : 0<√(2:ℝ) := by positivity
  apply (div_eq_iff hp.ne').2
  have hs := sq_sqrt (by norm_num : (0:ℝ)≤2)
  nlinarith only [hs]

private theorem eta_sq : eta^2=1/2 := by
  rw [eta_eq]
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2)]

/-- The paper's weighted opposite-wall expression is exactly the ambient
    planar score of the directed facet in the representative frame. -/
theorem transport_folded_score {m : ℕ} (hm : 3≤m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h)
    {t : ℝ} (ht₀ : 0≤t) (ht₁ : t≤π/4) :
    score (fun u => h (pull (rotationFrame (π/4-t)) u)) (ray (π/4-t)) =
      foldedScore m t := by
  let θ := π/4-t
  have hθ₀ : 0≤θ := by dsimp only [θ]; linarith
  have hθ₁ : θ≤π/4 := by dsimp only [θ]; linarith
  have hc : 0<cos θ := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos])
  have hsθ : 0≤sin θ := sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith [pi_pos])
  have hct : 0<cos t := cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos])
  have ha : (ray θ) 0=cos θ := rfl
  have hb : (ray θ) 1=sin θ := rfl
  change score (fun u => h (pull (rotationFrame θ) u)) (ray θ)=foldedScore m t
  simp only [score,mass,weighted,Fin.sum_univ_two,ha,hb,abs_of_nonneg hc.le,abs_of_nonneg hsθ,
    polarity,not_lt.mpr hc.le,not_lt.mpr hsθ,ite_false,pull_ray_self,pull_wall_x,pull_wall_y]
  rw [support_normal hm hs,support_value hm hs,support_value hm hs]
  have hax : π-θ=3*π/4+t := by dsimp only [θ]; ring
  have hay : 3*π/2-θ=5*π/4+t := by dsimp only [θ]; ring
  rw [hax,hay]
  unfold foldedScore wallScore
  have hC : cos θ = eta*(cos t+sin t) := by
    dsimp [θ]; rw [cos_sub,cos_pi_div_four,sin_pi_div_four,←eta_eq]; ring
  have hS : sin θ = eta*(cos t-sin t) := by
    dsimp [θ]; rw [sin_sub,cos_pi_div_four,sin_pi_div_four,←eta_eq]; ring
  have hsum : cos θ+sin θ=2*eta*cos t := by rw [hC,hS]; ring
  have hη : 0<eta := by unfold eta; positivity
  rw [hsum,hC,hS,tan_eq_sin_div_cos]
  field_simp [hct.ne',hη.ne']
  nlinarith only [eta_sq]

/-- The folded minimum is achieved by a proper pair whenever the
    narrow-base condition of the support criterion is available. -/
theorem proper_fit_at_even_candidate {m : ℕ} (hm : 10≤m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h)
    (hOut : regularWallPolygon m⊆disc (109/100)) :
    FitsFamily (fun a : properFrames => imageBase (regularWallPolygon m) a.val)
      (foldedScore m (halfStep m)) := by
  let t := halfStep m
  let θ := π/4-t
  have hm3 : 3≤m := by omega
  have hmpos : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have ht0 : 0≤t := by dsimp only [t,halfStep,beta]; positivity
  have ht1 : t≤π/4 := by
    have h := twice_beta_lt_pi hm3
    unfold t halfStep
    linarith only [h]
  have hv : ray θ∈circle := by change dot (ray θ) (ray θ)=1; rw [dot_ray,sub_self,cos_zero]
  have hh := proper_fit_at_frame_score hs (disc_one_subset_regular_wall m) hOut
    (properFrames_subset_frames (rotationFrame_proper θ)) (circle_nonzero hv)
  change FitsFamily (fun a : properFrames => imageBase (regularWallPolygon m) a.val)
    (score (fun u => h (pull (rotationFrame (π/4-t)) u)) (ray (π/4-t))) at hh
  rwa [transport_folded_score hm3 hs ht0 ht1] at hh

#print axioms rotationFrame_proper
#print axioms transport_folded_score
#print axioms proper_fit_at_even_candidate

end P3Cyl8NEvenTransport15t
