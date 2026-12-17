import p4_weak_separation_1217_astra

/-! Quantitative stability of weak separation at inscribed-ball contact. -/
namespace PackLean.P4

/-- The angular deficit of the unit separator is controlled by the excess
    in center distance above the contact distance 2. -/
theorem contact_gap_normalized_sq {r q δ : ℝ}
    (hδ : 0 ≤ δ) (hq : 2 ≤ q) (hqr : q ≤ r) (hr : r ≤ 2 + δ) :
    2 - 2 * (r⁻¹ * q) ≤ δ := by
  have hr2 : 2 ≤ r := hq.trans hqr
  have hrp : 0 < r := by linarith
  have hmul : 2 * δ ≤ δ * r := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hr2)]
  calc
    2 - 2 * (r⁻¹ * q) = 2 * (r - q) / r := by
      field_simp [hrp.ne']
    _ ≤ δ := (div_le_iff₀ hrp).2 (by linarith)

variable {E : Type*} [NormedAddCommGroup E]

private theorem interior_nonempty_of_unitBall' {A : Set E} {a : E}
    (h : Metric.closedBall a 1 ⊆ A) : (interior A).Nonempty := by
  refine ⟨a, interior_maximal (Metric.ball_subset_closedBall.trans h)
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For almost tangent inscribed unit balls, a separating unit normal remains
    close to the direction of the line joining their centers. Here `t` is the
    separator offset from the central ball's center. -/
theorem contact_stability {A B : Set E} {z : E} {δ : ℝ}
    (hδ : 0 ≤ δ) (hz : ‖z‖ ≤ 2 + δ)
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAb : Metric.closedBall 0 1 ⊆ A) (hBb : Metric.closedBall z 1 ⊆ B)
    (hd : Disjoint (interior A) (interior B)) :
    ∃ (u : E) (t : ℝ), ‖u‖ = 1 ∧ 2 ≤ inner ℝ u z ∧
      1 ≤ t ∧ t ≤ 1 + δ ∧
      (∀ x ∈ A, inner ℝ u x ≤ t) ∧ (∀ y ∈ B, t ≤ inner ℝ u y) ∧
      ‖u - ‖z‖⁻¹ • z‖ ≤ Real.sqrt δ := by
  obtain ⟨u, t, hu, hfa, hfb, _, _⟩ := weak_separator_unit_inner hA hB
    (interior_nonempty_of_unitBall' hAb) (interior_nonempty_of_unitBall' hBb) hd
  have huA : u ∈ A := hAb (by simp [Metric.mem_closedBall, dist_zero_right, hu])
  have hwB : z - u ∈ B := by
    apply hBb
    rw [Metric.mem_closedBall, dist_eq_norm, show z - u - z = -u by abel, norm_neg, hu]
  have h1 := hfa u huA
  rw [real_inner_self_eq_norm_sq, hu, one_pow] at h1
  have h2 := hfb (z - u) hwB
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow] at h2
  have hq : 2 ≤ inner ℝ u z := by linarith
  have hqr : inner ℝ u z ≤ ‖z‖ := by
    simpa [hu] using real_inner_le_norm u z
  have ht : t ≤ 1 + δ := by linarith
  have hzp : 0 < ‖z‖ := by linarith
  let p : E := ‖z‖⁻¹ • z
  have hp : ‖p‖ = 1 := by
    change ‖‖z‖⁻¹ • z‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzp), inv_mul_cancel₀ hzp.ne']
  have hsq : ‖u - p‖ ^ 2 ≤ δ := by
    rw [norm_sub_sq_real, hu, hp, one_pow]
    have hproj : inner ℝ u p = ‖z‖⁻¹ * inner ℝ u z := by
      change inner ℝ u (‖z‖⁻¹ • z) = ‖z‖⁻¹ * inner ℝ u z
      exact real_inner_smul_right u z _
    rw [hproj]
    linarith [contact_gap_normalized_sq hδ hq hqr hz]
  exact ⟨u, t, hu, hq, h1, ht, hfa, hfb, Real.le_sqrt_of_sq_le hsq⟩

/-- Transfer the approximate support test to the normalized center direction.
    Only the two points tested, not global central symmetry, are required. -/
theorem contact_stability_abs_center_inner {A B : Set E} {z x : E} {δ : ℝ}
    (hδ : 0 ≤ δ) (hz : ‖z‖ ≤ 2 + δ)
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAb : Metric.closedBall 0 1 ⊆ A) (hBb : Metric.closedBall z 1 ⊆ B)
    (hd : Disjoint (interior A) (interior B))
    (hx : x ∈ A) (hnx : -x ∈ A) :
    |inner ℝ (‖z‖⁻¹ • z) x| ≤ 1 + δ + Real.sqrt δ * ‖x‖ := by
  obtain ⟨u, t, _, _, _, ht, hfa, _, hangle⟩ := contact_stability hδ hz hA hB hAb hBb hd
  have hneg := hfa (-x) hnx
  rw [inner_neg_right] at hneg
  have habsu : |inner ℝ u x| ≤ t := abs_le.mpr ⟨by linarith, hfa x hx⟩
  let p : E := ‖z‖⁻¹ • z
  have hdist : ‖p - u‖ ≤ Real.sqrt δ := by
    rw [norm_sub_rev]
    exact hangle
  have hdiff := (abs_real_inner_le_norm (p - u) x).trans
    (mul_le_mul_of_nonneg_right hdist (norm_nonneg x))
  rw [inner_sub_left] at hdiff
  change |inner ℝ p x| ≤ 1 + δ + Real.sqrt δ * ‖x‖
  calc
    |inner ℝ p x| = |(inner ℝ p x - inner ℝ u x) + inner ℝ u x| := by rw [sub_add_cancel]
    _ ≤ |inner ℝ p x - inner ℝ u x| + |inner ℝ u x| := abs_add_le _ _
    _ ≤ 1 + δ + Real.sqrt δ * ‖x‖ := by linarith

#print axioms contact_gap_normalized_sq
#print axioms contact_stability
#print axioms contact_stability_abs_center_inner

end PackLean.P4
