import p4_contact_stability_1217_astra
import p4_near_sign_rounding_1217_astra
import p4_quantitative_hadamard_rounding_1217_astra

/-! Quantitative conversion from controlled ball centers to signed directions.
    Cell geometry must provide the displacement estimates separately. -/
namespace PackLean.P4

open scoped BigOperators InnerProductSpace

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normalization changes the error from a positive-length target in a
    unit direction by at most twice the unnormalized relative error. -/
theorem normalized_direction_le {S : ℝ} {z v : F}
    (hS : 0 < S) (hz : 0 < ‖z‖) (hv : ‖v‖ = 1) :
    ‖‖z‖⁻¹ • z - v‖ ≤ 2 * ‖z - S • v‖ / S := by
  let p : F := ‖z‖⁻¹ • z
  have hp : ‖p‖ = 1 := by
    change ‖‖z‖⁻¹ • z‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']
  have hrp : ‖z‖ • p = z := by
    change ‖z‖ • (‖z‖⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
  have hrad : |S - ‖z‖| ≤ ‖z - S • v‖ := by
    have h := abs_norm_sub_norm_le z (S • v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS, hv, mul_one] at h
    rwa [abs_sub_comm]
  have hd : S • (p - v) = (S - ‖z‖) • p + (z - S • v) := by
    calc
      _ = (S - ‖z‖) • p + (‖z‖ • p - S • v) := by rw [smul_sub, sub_smul]; abel
      _ = _ := by rw [hrp]
  apply (le_div_iff₀ hS).2
  calc
    ‖‖z‖⁻¹ • z - v‖ * S = ‖S • (p - v)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS]; exact mul_comm _ _
    _ = ‖(S - ‖z‖) • p + (z - S • v)‖ := by rw [hd]
    _ ≤ ‖(S - ‖z‖) • p‖ + ‖z - S • v‖ := norm_add_le _ _
    _ ≤ 2 * ‖z - S • v‖ := by
      rw [norm_smul, Real.norm_eq_abs, hp, mul_one]
      linarith

/-- The center and cell errors in the quantitative simplex argument imply
    a direction error of at most `5δ`. -/
theorem displaced_center_direction_le {S δ : ℝ} {X c v : F}
    (hS : 2 ≤ S) (hz : 0 < ‖X - c‖) (hv : ‖v‖ = 1)
    (hc : ‖c‖ ≤ δ) (hX : ‖X - S • v‖ ≤ 4 * δ) :
    ‖‖X - c‖⁻¹ • (X - c) - v‖ ≤ 5 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg c).trans hc
  have hSp : 0 < S := by linarith
  apply (normalized_direction_le hSp hz hv).trans
  have hdist : ‖X - c - S • v‖ ≤ 5 * δ := by
    rw [show X - c - S • v = X - S • v - c by abel]
    linarith [norm_sub_le (X - S • v) c]
  apply (div_le_iff₀ hSp).2
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr hS)]

end Normed

abbrev QuantVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- One outer body yields an integer sign row close to its target vertex,
    measured in the central body's coordinates. `A` and `B` are translated
    by the central center, so the inscribed balls are at `0` and `X-c`. -/
theorem near_contact_sign_of_displaced_centers {d : ℕ} (hd : 0 < d)
    {S δ : ℝ} {X c v : QuantVec d} {A B : Set (QuantVec d)}
    (O : QuantVec d ≃ₗᵢ[ℝ] QuantVec d)
    (hS : 2 ≤ S) (hv : ‖v‖ = 1)
    (hc : ‖c‖ ≤ δ) (hX : ‖X - S • v‖ ≤ 4 * δ)
    (hXS : ‖X‖ ≤ S) (hSC : S + ‖c‖ ≤ 2 + δ)
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAb : Metric.closedBall 0 1 ⊆ A) (hBb : Metric.closedBall (X - c) 1 ⊆ B)
    (hdis : Disjoint (interior A) (interior B))
    (hAxis : ∀ j : Fin d, O (EuclideanSpace.single j (Real.sqrt (d : ℝ))) ∈ A)
    (hAxisNeg : ∀ j : Fin d, -O (EuclideanSpace.single j (Real.sqrt (d : ℝ))) ∈ A) :
    ∃ (s : Fin d → ℤ) (f : QuantVec d),
      (∀ j, s j = 1 ∨ s j = -1) ∧
      (∀ j, f.ofLp j = (Real.sqrt (d : ℝ))⁻¹ * (s j : ℝ)) ∧
      ‖f‖ = 1 ∧ ‖f - O.symm v‖ ≤ 3 * Real.sqrt δ + 5 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg c).trans hc
  have hZ : ‖X - c‖ ≤ 2 + δ := by linarith [norm_sub_le X c]
  obtain ⟨u, t, hu, hq, _, ht, hfa, _, hclose⟩ :=
    contact_stability hδ hZ hA hB hAb hBb hdis
  have hZp : 0 < ‖X - c‖ := by
    have hqz := real_inner_le_norm u (X - c)
    rw [hu, one_mul] at hqz
    linarith
  let p : QuantVec d := ‖X - c‖⁻¹ • (X - c)
  have hpv : ‖p - v‖ ≤ 5 * δ := displaced_center_direction_le hS hZp hv hc hX
  have huv : ‖u - v‖ ≤ Real.sqrt δ + 5 * δ := by
    rw [show u - v = (u - p) + (p - v) by abel]
    linarith [norm_add_le (u - p) (p - v)]
  have huO : ‖O.symm u‖ = 1 := by simpa using hu
  have hcap (j : Fin d) : Real.sqrt (d : ℝ) * |(O.symm u).ofLp j| ≤ 1 + δ := by
    let a := EuclideanSpace.single j (Real.sqrt (d : ℝ))
    have ha := hfa (O a) (hAxis j)
    have hn := hfa (-O a) (hAxisNeg j)
    rw [inner_neg_right] at hn
    have hb : |inner ℝ u (O a)| ≤ t := abs_le.mpr ⟨by linarith, ha⟩
    have hi : inner ℝ (O.symm u) a = inner ℝ u (O a) := by
      rw [← O.inner_map_map (O.symm u) a, O.apply_symm_apply]
    rw [← hi] at hb
    change |inner ℝ (O.symm u) (EuclideanSpace.single j (Real.sqrt (d : ℝ)))| ≤ t at hb
    rw [EuclideanSpace.inner_single_right] at hb
    change |Real.sqrt (d : ℝ) * (O.symm u).ofLp j| ≤ t at hb
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hb
    exact hb.trans ht
  obtain ⟨s, f, hs, hf, hfn, hfu⟩ := near_sign_rounding hd (O.symm u) huO hδ hcap
  have hOuv : ‖O.symm u - O.symm v‖ ≤ Real.sqrt δ + 5 * δ := by
    rw [← map_sub, O.symm.norm_map]
    exact huv
  have hroot : Real.sqrt (2 * δ) ≤ 2 * Real.sqrt δ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Real.sq_sqrt hδ]
  refine ⟨s, f, hs, hf, hfn, ?_⟩
  rw [show f - O.symm v = (f - O.symm u) + (O.symm u - O.symm v) by abel]
  linarith [norm_add_le (f - O.symm u) (O.symm u - O.symm v)]

/-- Once the quantitative simplex cell estimates have matched each
    outer center to a vertex, the actual translated-body contacts force
    an integer Hadamard matrix. This does not prove the center estimates. -/
theorem hadamard_of_near_center_system {d : ℕ} (hd : 2 ≤ d)
    {S δ : ℝ} {c : QuantVec d} {A : Set (QuantVec d)}
    (O : QuantVec d ≃ₗᵢ[ℝ] QuantVec d)
    (v X : Fin (d + 1) → QuantVec d) (B : Fin (d + 1) → Set (QuantVec d))
    (hS : 2 ≤ S) (hv : ∀ i, ‖v i‖ = 1)
    (hGram : ∀ i k, i ≠ k → inner ℝ (v i) (v k) = -1 / (d : ℝ))
    (hc : ‖c‖ ≤ δ) (hδ : δ < 1 / (100 * (d : ℝ) ^ 2))
    (hX : ∀ i, ‖X i - S • v i‖ ≤ 4 * δ)
    (hXS : ∀ i, ‖X i‖ ≤ S) (hSC : S + ‖c‖ ≤ 2 + δ)
    (hA : Convex ℝ A) (hB : ∀ i, Convex ℝ (B i))
    (hAb : Metric.closedBall 0 1 ⊆ A)
    (hBb : ∀ i, Metric.closedBall (X i - c) 1 ⊆ B i)
    (hdis : ∀ i, Disjoint (interior A) (interior (B i)))
    (hAxis : ∀ j : Fin d, O (EuclideanSpace.single j (Real.sqrt (d : ℝ))) ∈ A)
    (hAxisNeg : ∀ j : Fin d, -O (EuclideanSpace.single j (Real.sqrt (d : ℝ))) ∈ A) :
    ∃ M : P4HadamardCore.Square d, M.IsHadamard := by
  have hd0 : 0 < d := by omega
  refine P4QuantitativeHadamard.hadamard_of_approx_coordinates hd (fun i => O.symm (v i))
    (fun i => by simpa using hv i) ?_ ((norm_nonneg c).trans hc) hδ ?_
  · intro i k hik
    rw [O.symm.inner_map_map]
    exact hGram i k hik
  · intro i
    obtain ⟨s, f, hs, hf, _, hdist⟩ := near_contact_sign_of_displaced_centers hd0 O
      hS (hv i) hc (hX i) (hXS i) hSC hA (hB i) hAb (hBb i) (hdis i) hAxis hAxisNeg
    exact ⟨s, f, hs, hf, hdist⟩

#print axioms normalized_direction_le
#print axioms displaced_center_direction_le
#print axioms near_contact_sign_of_displaced_centers
#print axioms hadamard_of_near_center_system

end PackLean.P4
