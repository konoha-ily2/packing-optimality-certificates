import p3_cyl8n_odd_scalar_stage15t_1217_astra
import p3_cyl8n_nonagon_spec_stage15v_1217_astra

/-! CYL8N 15t-odd: exact minimax along the folded nonagon facet-angle
family, with exact support maxima from 15o. The outer D4/facet reduction
from arbitrary poses is a separate interface. -/
namespace P3Cyl8NNonagonAngles15t
open Real Set Cyl8Planar P3Cyl8NCap15c P3Cyl8NOddScalar15t
local notation "β" => Cyl8Planar.beta 9
local notation "R" => Cyl8Planar.radius 9
local notation "a" => (3*β/4)
local notation "α" => (β/4)

noncomputable def foldedScore (h : Plane → ℝ) (t : ℝ) : ℝ :=
  let x := h (ray (3*π/4+t))
  let y := h (ray (5*π/4+t))
  eta/cos t+(x+y)/2+tan t*(x-y)/2

private theorem support_at_arc {h : Plane → ℝ} (hs : IsSupport (regularWallPolygon 9) h)
    (k : ℤ) (θ : ℝ) (hl : 2*β*(k:ℝ) ≤ θ) (hr : θ ≤ 2*β*(k:ℝ)+2*β) :
    h (ray θ)=R*cos (θ-(2*β*(k:ℝ)+β)) := by
  let s := θ-2*β*(k:ℝ)
  have h := support_in_wall_arc (by norm_num : 3≤9) k (s:=s) (by dsimp [s]; linarith)
    (by dsimp [s]; linarith)
  have hθ : 2*β*(k:ℝ)+s=θ := by dsimp [s]; ring
  have hf : s-β=θ-(2*β*(k:ℝ)+β) := by dsimp [s]; ring
  rw [hθ,hf] at h
  obtain ⟨q,hq,hqe⟩ := (hs (ray θ)).2
  obtain ⟨p,hp,hpe⟩ := h.2
  exact le_antisymm (hqe ▸ h.1 q hq) (hpe ▸ (hs (ray θ)).1 p hp)

private theorem left_support {h : Plane → ℝ} (hs : IsSupport (regularWallPolygon 9) h)
    {t : ℝ} (ht : 0 ≤ t) (hhi : t ≤ 2*β-a) :
    h (ray (3*π/4+t))=R*cos (t-α) := by
  have hh := support_at_arc hs 3 (3*π/4+t)
    (by norm_num [Cyl8Planar.beta] at *; linarith [Real.pi_pos])
    (by norm_num [Cyl8Planar.beta] at *; linarith)
  rw [show 3*π/4+t-(2*β*((3:ℤ):ℝ)+β)=t-α by norm_num [Cyl8Planar.beta]; ring] at hh
  exact hh

private theorem first_right_support {h : Plane → ℝ} (hs : IsSupport (regularWallPolygon 9) h)
    {t : ℝ} (ht : 0 ≤ t) (hhi : t ≤ a) :
    h (ray (5*π/4+t))=R*cos (t+α) := by
  have hh := support_at_arc hs 5 (5*π/4+t)
    (by norm_num [Cyl8Planar.beta] at *; linarith [Real.pi_pos])
    (by norm_num [Cyl8Planar.beta] at *; linarith)
  rw [show 5*π/4+t-(2*β*((5:ℤ):ℝ)+β)=t+α by norm_num [Cyl8Planar.beta]; ring] at hh
  exact hh

private theorem middle_right_support {h : Plane → ℝ} (hs : IsSupport (regularWallPolygon 9) h)
    {t : ℝ} (ht : a ≤ t) (hhi : t ≤ 2*β-a) :
    h (ray (5*π/4+t))=R*cos (t-β-a) := by
  have hh := support_at_arc hs 6 (5*π/4+t)
    (by norm_num [Cyl8Planar.beta] at *; linarith)
    (by norm_num [Cyl8Planar.beta] at *; linarith [Real.pi_pos])
  rw [show 5*π/4+t-(2*β*((6:ℤ):ℝ)+β)=t-β-a by norm_num [Cyl8Planar.beta]; ring] at hh
  exact hh

theorem folded_eq_first {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon 9) h)
    {t : ℝ} (ht : 0 ≤ t) (hhi : t ≤ a) :
    foldedScore h t=first eta R α t := by
  have hβ := beta_pos (by norm_num : 0 < 9)
  have hX := left_support hs ht (by linarith only [hβ,hhi])
  have hY := first_right_support hs ht hhi
  dsimp only [foldedScore,first]
  rw [hX,hY,cos_sub,cos_add]
  ring

theorem folded_eq_middle {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon 9) h)
    {t : ℝ} (ht : a ≤ t) (hhi : t ≤ 2*β-a) :
    foldedScore h t=middle eta R a β (-1) t := by
  have hβ := beta_pos (by norm_num : 0 < 9)
  have hX := left_support hs (by linarith only [hβ,ht]) hhi
  have hY := middle_right_support hs ht hhi
  dsimp only [foldedScore,middle,midExtra]
  rw [hX,hY,show t-α=(t-β)+a by ring,cos_add,cos_sub (t-β) a]
  ring

private theorem hBeta : 0 < β := beta_pos (by norm_num)
private theorem hBetaHi : β < (35/100:ℝ) := by
  unfold Cyl8Planar.beta
  norm_num
  linarith only [Real.pi_lt_d2]
private theorem hRhi : R ≤ (1065/1000:ℝ) := by
  change (cos (π/9))⁻¹ ≤ _
  rw [←one_div]
  exact P3Cyl8NNonagonK15q.nonagon_radius_upper
private theorem hRlo : 1 ≤ R := by
  unfold Cyl8Planar.radius
  rw [←one_div]
  apply (le_div_iff₀ (cos_beta_pos (by norm_num : 3 ≤ 9))).2
  simpa only [one_mul] using cos_le_one β
private theorem hEtaHi : eta ≤ (708/1000:ℝ) := by
  apply (sq_le_sq₀ eta_nonneg (by norm_num)).1
  rw [eta_sq]
  norm_num

private theorem folded_first_min {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon 9) h)
    {t : ℝ} (ht : 0 ≤ t) (hhi : t ≤ a) : foldedScore h a ≤ foldedScore h t := by
  have ha0 : 0 ≤ a := by linarith [hBeta]
  have hα0 : 0 ≤ α := by linarith [hBeta]
  have hα : α≤(9/100:ℝ) := by linarith [hBetaHi]
  have ha : a≤(263/1000:ℝ) := by linarith [hBetaHi]
  have hSin := (sin_le hα0).trans hα
  have hCos : (99/100:ℝ) ≤ cos α := by
    have H := (sq_le_sq₀ hα0 (by norm_num : 0≤(9/100:ℝ))).2 hα
    linarith only [H,Real.one_sub_sq_div_two_le_cos (x:=α)]
  have hCosA : (96/100:ℝ) ≤ cos a := by
    have H := (sq_le_sq₀ ha0 (by norm_num : 0≤(263/1000:ℝ))).2 ha
    linarith only [H,Real.one_sub_sq_div_two_le_cos (x:=a)]
  have hCosA0 : 0≤cos a := by linarith
  have hR0 : 0≤R := by linarith [hRlo]
  rw [folded_eq_first hs ha0 le_rfl,folded_eq_first hs ht hhi]
  apply first_min_at_break ht hhi (by linarith [Real.pi_gt_three,ha])
  · exact mul_nonneg hR0 (by linarith)
  · have h1 := mul_le_mul_of_nonneg_left hSin hR0
    have h2 := mul_le_mul_of_nonneg_left hRlo (show 0≤(708/1000:ℝ) by norm_num)
    have h3 := mul_le_mul_of_nonneg_left (show (9/10:ℝ)≤cos α-sin α by linarith) hR0
    have h4 := mul_le_mul h3 hCosA (by norm_num : (0:ℝ)≤96/100)
      (mul_nonneg hR0 (by linarith))
    have h5 := mul_le_mul h4 hCosA (by norm_num : (0:ℝ)≤96/100)
      (mul_nonneg (mul_nonneg hR0 (by linarith)) hCosA0)
    nlinarith only [hEtaHi,h1,h2,h5,hRlo]

private theorem folded_middle_min {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon 9) h)
    {t : ℝ} (ht : a ≤ t) (hhi : t ≤ 2*β-a) : foldedScore h a ≤ foldedScore h t := by
  have ha0 : 0 ≤ a := by linarith [hBeta]
  have haβ : a≤β := by linarith [hBeta]
  have he : 2*β-a≤(3/4:ℝ) := by linarith [hBetaHi]
  rw [folded_eq_middle hs le_rfl (by linarith [hBeta]),folded_eq_middle hs ht hhi]
  apply middle_min_at_break eta_nonneg (radius_pos (by norm_num : 3≤9)).le ha0 haβ he
    (by norm_num) _ ⟨ht,hhi⟩
  have H := mul_le_mul hRhi hBetaHi.le hBeta.le (by norm_num : (0:ℝ)≤1065/1000)
  linarith only [H,eta_ge]

private theorem ray_support_ge_one {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon 9) h) (θ : ℝ) :
    1≤h (ray θ) := by
  have h0 : dot (ray θ) (ray θ)=1 := ray_mem_circle θ
  have h1 : ray θ∈disc 1 := by
    change dot (ray θ) (ray θ)≤1^2
    simp [h0]
  exact h0 ▸ (hs (ray θ)).1 _ (disc_one_subset_regular_wall 9 h1)

private theorem cos_eighth_upper : cos (π/8) ≤ (925/1000:ℝ) := by
  rw [cos_pi_div_eight]
  have hR : √(2:ℝ)≤(1415/1000:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have H : √(2+√(2:ℝ))≤(185/100:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt (by positivity)]
    linarith only [hR]
  linarith only [H]

theorem folded_break_eq_candidate {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon 9) h) :
    foldedScore h a=P3Cyl8NNonagonK15q.paperK := by
  rw [folded_eq_first hs (by linarith [hBeta]) le_rfl]
  unfold first P3Cyl8NNonagonK15q.paperK Cyl8Planar.radius
  rw [show β=P3Cyl8NNonagonK15q.beta by rfl,
      show (3*P3Cyl8NNonagonK15q.beta/4)=P3Cyl8NNonagonK15q.tilt by
        unfold P3Cyl8NNonagonK15q.beta P3Cyl8NNonagonK15q.tilt; ring,
      show P3Cyl8NNonagonK15q.beta/4=P3Cyl8NNonagonK15q.alpha by
        unfold P3Cyl8NNonagonK15q.beta P3Cyl8NNonagonK15q.alpha; ring]
  ring

private theorem folded_terminal_min {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon 9) h)
    {t : ℝ} (ht : 2*β-a≤t) (hhi : t≤π/4) : foldedScore h a ≤ foldedScore h t := by
  have h0 : 0≤t := by linarith [hBeta]
  have htc : 0<cos t := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have htcUpper : cos t≤(925/1000:ℝ) := by
    have hπ : π/8≤t := by unfold Cyl8Planar.beta at ht; norm_num at ht; linarith [Real.pi_pos]
    exact (cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [hhi,Real.pi_pos]) hπ).trans cos_eighth_upper
  have hSin0 := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos] : t≤π)
  have ht0 : 0≤tan t := by
    rw [tan_eq_sin_div_cos]
    exact div_nonneg hSin0 htc.le
  have ht1 : tan t≤1 := by
    rw [tan_eq_sin_div_cos,(div_le_iff₀ htc),one_mul]
    have H := sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos] : π/4≤π/2) hhi
    have H' := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos] : π/4≤π) hhi
    rw [sin_pi_div_four] at H
    rw [cos_pi_div_four] at H'
    exact H.trans H'
  have hLow : (763/1000:ℝ) ≤ eta/cos t :=
    (le_div_iff₀ htc).2 (by linarith only [eta_ge,htcUpper])
  have hx := ray_support_ge_one hs (3*π/4+t)
  have hy := ray_support_ge_one hs (5*π/4+t)
  have h1 := mul_nonneg (show 0≤1+tan t by linarith) (sub_nonneg.mpr hx)
  have h2 := mul_nonneg (show 0≤1-tan t by linarith) (sub_nonneg.mpr hy)
  rw [folded_break_eq_candidate hs]
  dsimp only [foldedScore]
  nlinarith only [P3Cyl8NNonagonK15q.paperK_strict_upper,hLow,h1,h2]

/-- The exact candidate minimizes the scalar score over the full folded
angle range of the genuine nonagon support function. -/
theorem folded_nonagon_minimized {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon 9) h) :
    (∀ t∈Icc 0 (π/4), P3Cyl8NNonagonK15q.paperK ≤ foldedScore h t) ∧
      a∈Icc 0 (π/4) ∧ foldedScore h a=P3Cyl8NNonagonK15q.paperK := by
  refine ⟨?_,⟨by linarith [hBeta],by unfold Cyl8Planar.beta; norm_num; linarith [Real.pi_pos]⟩,
    folded_break_eq_candidate hs⟩
  intro t ht
  rw [←folded_break_eq_candidate hs]
  by_cases h : t≤a
  · exact folded_first_min hs ht.1 h
  · by_cases h' : t≤2*β-a
    · exact folded_middle_min hs (le_of_not_ge h) h'
    · exact folded_terminal_min hs (le_of_not_ge h') ht.2

/-- Retain the exact constructive upper bound, not just its decimal
relaxation, at the same PlanarLeast notion as the transfer theorem. -/
theorem genuine_nonagon_K_le_candidate {K : ℝ}
    (hK : P3Cyl8NLower15r.PlanarLeast P3Cyl8NNonagonModel15v.wallBase K) :
    K≤P3Cyl8NNonagonK15q.paperK := by
  have hK' := hK
  unfold P3Cyl8NLower15r.PlanarLeast at hK'
  rw [P3Cyl8NNonagonModel15v.encode_wallBase] at hK'
  have hM := P3Cyl8NPlanar15l.mirrorLowerBound_of_least_fitsFamily hK'
    P3Cyl8NNonagonModel15v.turnFrame P3Cyl8NNonagonModel15v.turnFrame_mem
    P3Cyl8NNonagonModel15v.nonagonBase_eq_rotated_wall
  obtain ⟨c,hFit,hOpp,hd⟩ := P3Cyl8NNonagonPlacement15q.nonagon_halfturn_witness
  rw [←P3Cyl8NNonagonK15q.witnessK_eq_paperK]
  exact hM _ c hFit hOpp hd

#print axioms folded_nonagon_minimized
#print axioms genuine_nonagon_K_le_candidate
end P3Cyl8NNonagonAngles15t

